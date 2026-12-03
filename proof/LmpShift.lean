import LmpAlphabet
import LmpBlocks

/-! Physical invariant block sets, together with their dimensions.
    Saturation allows any digit phase of the blocks. -/

open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace CantorTransfers.LMP
noncomputable section
open Classical

abbrev Code (p : ℕ) := ℕ → Fin p
abbrev Word (p a : ℕ) := Fin a → Fin p

def shiftCode {p : ℕ} (n : ℕ) (u : Code p) : Code p := fun i => u (n+i)
def directCodes {p a : ℕ} (A : Finset (Word p a)) : Set (Code p) :=
  {u | ∀ j : ℕ, atBlock u (j*a) a ∈ A}
def phaseCodes {p a : ℕ} (A : Finset (Word p a)) : Set (Code p) :=
  ⋃ r : Fin a, shiftCode r.val '' directCodes A

theorem shift_add {p : ℕ} (a b : ℕ) (u : Code p) :
    shiftCode a (shiftCode b u) = shiftCode (a+b) u := by
  funext i
  exact congrArg u (by omega)

theorem shift_zero {p : ℕ} (u : Code p) : shiftCode 0 u = u := by
  funext i
  simp [shiftCode]

theorem direct_closed {p a : ℕ} (A : Finset (Word p a)) : IsClosed (directCodes A) := by
  have he : directCodes A =
      ⋂ j : ℕ, (fun u : Code p => atBlock u (j*a) a) ⁻¹' (A : Set (Word p a)) := by
    ext u
    simp [directCodes]
  rw [he]
  exact isClosed_iInter (fun j => A.finite_toSet.isClosed.preimage
    (continuous_pi fun i => continuous_apply (j*a+i.val)))

theorem continuous_shift {p : ℕ} (n : ℕ) : Continuous (@shiftCode p n) :=
  continuous_pi fun i => continuous_apply (n+i)

theorem phase_compact {p a : ℕ} (A : Finset (Word p a)) : IsCompact (phaseCodes A) :=
  isCompact_iUnion fun r => (direct_closed A).isCompact.image (continuous_shift r.val)

theorem shift_direct {p a : ℕ} {A : Finset (Word p a)} (ha : 0 < a) (hne : A.Nonempty) :
    shiftCode a '' directCodes A = directCodes A := by
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩ j
    convert hv (j+1) using 1
    funext i
    change v (a+(j*a+i.val)) = v ((j+1)*a+i.val)
    congr 1
    ring
  · intro hu
    obtain ⟨w,hw⟩ := hne
    let U := fun j : ℕ => if j=0 then w else atBlock u ((j-1)*a) a
    refine ⟨flatten ha U,?_,?_⟩
    · intro j
      rw [atBlock_flatten]
      obtain rfl | hj := eq_or_ne j 0
      · simpa [U] using hw
      · simpa [U,hj] using hu (j-1)
    · funext i
      have hi := congrFun (atBlock_flatten ha U (i/a+1)) (⟨i%a,Nat.mod_lt _ ha⟩ : Fin a)
      change flatten ha U ((i/a+1)*a+i%a) = _ at hi
      have ht : (i/a+1)*a+i%a = a+i := by
        rw [Nat.add_mul,Nat.one_mul]
        have := Nat.div_add_mod' i a
        omega
      rw [ht] at hi
      change flatten ha U (a+i) = _
      simpa [U,atBlock,Nat.div_add_mod'] using hi

theorem shift_phase {p a : ℕ} {A : Finset (Word p a)} (ha : 0 < a) (hne : A.Nonempty) :
    shiftCode 1 '' phaseCodes A = phaseCodes A := by
  have hf := shift_direct ha hne
  ext u
  constructor
  · rintro ⟨_,hphase,rfl⟩
    obtain ⟨r,v,hd,rfl⟩ := mem_iUnion.mp hphase
    rw [shift_add]
    by_cases hr : 1+r.val < a
    · exact mem_iUnion.mpr ⟨⟨_,hr⟩,v,hd,rfl⟩
    · have he : 1+r.val = a := by have := r.isLt; omega
      have hx : shiftCode a v ∈ directCodes A := hf ▸ ⟨v,hd,rfl⟩
      rw [he]
      exact mem_iUnion.mpr ⟨⟨0,ha⟩,_,hx,shift_zero _⟩
  · intro hu
    obtain ⟨r,v,hv,rfl⟩ := mem_iUnion.mp hu
    by_cases hr : r.val = 0
    · obtain ⟨w,hw,he⟩ := (show v ∈ shiftCode a '' directCodes A by rwa [hf])
      have heq : shiftCode 1 (shiftCode (a-1) w) = shiftCode r.val v := by
        rw [shift_add,show 1+(a-1) = a by omega,he,hr,shift_zero]
      exact ⟨shiftCode (a-1) w,mem_iUnion.mpr ⟨⟨a-1,by omega⟩,w,hw,rfl⟩,heq⟩
    · refine ⟨shiftCode (r.val-1) v,mem_iUnion.mpr ⟨⟨r.val-1,by have := r.isLt; omega⟩,v,hv,rfl⟩,?_⟩
      rw [shift_add,show 1+(r.val-1) = r.val by omega]

def encodeAlphabet {p a : ℕ} (hp : 0 < p) (A : Finset (Word p a)) :
    Fin A.card ↪ Fin (p^a) where
  toFun i := wordDigit (A.equivFin.symm i).val
  inj' := by
    intro i j h
    apply A.equivFin.symm.injective
    apply Subtype.ext
    exact word_injective hp a (congrArg Fin.val h)

theorem direct_image {p a : ℕ} (hp : 1 < p) (ha : 0 < a) (A : Finset (Word p a)) :
    Real.ofDigits '' directCodes A = range (alphabetCode (encodeAlphabet (by omega : 0 < p) A)) := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    let v (j : ℕ) := A.equivFin (⟨atBlock u (j*a) a,hu j⟩:A)
    refine ⟨v,?_⟩
    rw [← ofDigits_pack hp ha u]
    apply congrArg Real.ofDigits
    funext j
    change wordDigit (A.equivFin.symm (A.equivFin (⟨_,hu j⟩:A))).val = _
    rw [Equiv.symm_apply_apply]
    rfl
  · rintro ⟨v,rfl⟩
    let w (j : ℕ) := (A.equivFin.symm (v j)).val
    refine ⟨flatten ha w,fun j => ?_,?_⟩
    · rw [atBlock_flatten]
      exact (A.equivFin.symm (v j)).property
    · rw [← ofDigits_pack hp ha (flatten ha w)]
      apply congrArg Real.ofDigits
      funext j
      change wordDigit (atBlock (flatten ha w) (j*a) a) = wordDigit (w j)
      rw [atBlock_flatten]

theorem phase_image_dimension {p a : ℕ} (hp : 1 < p) (ha : 0 < a) (A : Finset (Word p a)) :
    dimH (Real.ofDigits '' phaseCodes A) = dimH (Real.ofDigits '' directCodes A) := by
  let S := Real.ofDigits '' directCodes A
  have hx (r : ℕ) : Real.ofDigits '' (shiftCode r '' directCodes A) ⊆
      ⋃ t : Fin (p^r), (fun x : ℝ => (p:ℝ)^r*x-t.val) '' S := by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    refine mem_iUnion.mpr ⟨wordDigit (atBlock u 0 r),_,⟨u,hu,rfl⟩,?_⟩
    have he := word_tail_identity hp u 0 r
    change (p:ℝ)^r*Real.ofDigits u-(wordNat r (atBlock u 0 r):ℝ) =
      Real.ofDigits (fun i => u (r+i))
    simpa [tail] using sub_eq_of_eq_add' he
  have hL (r t : ℕ) : LipschitzWith ⟨(p:ℝ)^r,by positivity⟩ (fun x : ℝ => (p:ℝ)^r*x-t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq]
    rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) r)]
    exact le_rfl
  apply le_antisymm
  · rw [phaseCodes,image_iUnion,dimH_iUnion]
    apply iSup_le
    intro r
    apply (dimH_mono (hx r.val)).trans
    rw [dimH_iUnion]
    exact iSup_le (fun t => (hL r.val t.val).dimH_image_le S)
  · apply dimH_mono (image_mono ?_)
    intro u hu
    exact mem_iUnion.mpr ⟨⟨0,ha⟩,u,hu,shift_zero u⟩

#print axioms phase_compact
#print axioms shift_phase
#print axioms direct_image
#print axioms phase_image_dimension

end
end CantorTransfers.LMP
