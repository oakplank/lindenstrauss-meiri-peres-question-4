import LmpShift

/-! Joining finite words preserves their physical digit systems. -/

open Finset Set
namespace CantorTransfers.LMP
noncomputable section
open Classical

def joinWords {p a b : ℕ} (A : Finset (Word p a)) (B : Finset (Word p b)) :
    Finset (Word p (a+b)) :=
  (A ×ˢ B).image (fun t => Fin.append t.1 t.2)

theorem append_inj {p a b : ℕ} : Function.Injective
    (fun t : Word p a × Word p b => Fin.append t.1 t.2) := by
  rintro ⟨u,v⟩ ⟨x,y⟩ he
  apply Prod.ext
  · exact funext (fun i => by simpa using congrFun he (i.castAdd b))
  · exact funext (fun i => by simpa using congrFun he (i.natAdd a))

theorem card_join {p a b : ℕ} (A : Finset (Word p a)) (B : Finset (Word p b)) :
    (joinWords A B).card = A.card*B.card := by
  rw [joinWords,card_image_of_injective _ append_inj,card_product]

theorem mem_join_append {p a b : ℕ} (A : Finset (Word p a)) (B : Finset (Word p b))
    (u : Word p a) (v : Word p b) :
    Fin.append u v ∈ joinWords A B ↔ u ∈ A ∧ v ∈ B := by
  constructor
  · intro h
    obtain ⟨t,ht,he⟩ := mem_image.mp h
    have ht' : t = (u,v) := append_inj he
    simpa [ht'] using ht
  · intro h
    exact mem_image.mpr ⟨(u,v),mem_product.mpr h,rfl⟩

theorem atBlock_join {p : ℕ} (u : Code p) (t a b : ℕ) :
    atBlock u t (a+b) = Fin.append (atBlock u t a) (atBlock u (t+a) b) := by
  apply funext
  apply Fin.addCases
  · intro i
    simp [atBlock,Fin.append_left]
  · intro i
    simp [atBlock,Fin.append_right,Nat.add_assoc]

theorem join_mono {p a b : ℕ} {A C : Finset (Word p a)} {B D : Finset (Word p b)}
    (hA : A ⊆ C) (hB : B ⊆ D) : joinWords A B ⊆ joinWords C D := by
  rintro _ hw
  obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp hw
  exact (mem_join_append C D u v).mpr ⟨hA (mem_product.mp hu).1,hB (mem_product.mp hu).2⟩

theorem phase_mono {p a : ℕ} {A B : Finset (Word p a)} (h : A ⊆ B) :
    phaseCodes A ⊆ phaseCodes B := by
  intro u hu
  obtain ⟨r,v,hv,rfl⟩ := mem_iUnion.mp hu
  exact mem_iUnion.mpr ⟨r,v,fun j => h (hv j),rfl⟩

theorem direct_double {p a : ℕ} (A : Finset (Word p a)) :
    directCodes (joinWords A A) = directCodes A := by
  ext u
  constructor
  · intro hu j
    have hh := hu (j/2)
    rw [atBlock_join,mem_join_append] at hh
    by_cases he : j%2 = 0
    · have hval : j = 2*(j/2) := by omega
      have hidx : j*a = j/2*(a+a) :=
        (congrArg (fun t => t*a) hval).trans (by ring)
      rw [hidx]
      exact hh.1
    · have hval : j = 2*(j/2)+1 := by omega
      have hidx : j*a = j/2*(a+a)+a :=
        (congrArg (fun t => t*a) hval).trans (by ring)
      rw [hidx]
      exact hh.2
  · intro hu j
    rw [atBlock_join,mem_join_append]
    rw [show j*(a+a) = (2*j)*a by ring,show (2*j)*a+a = (2*j+1)*a by ring]
    exact ⟨hu _,hu _⟩

theorem phase_double {p a : ℕ} (ha : 0 < a) {A : Finset (Word p a)} (hA : A.Nonempty) :
    phaseCodes (joinWords A A) = phaseCodes A := by
  ext u
  constructor
  · intro hu
    obtain ⟨r,v,hv,rfl⟩ := mem_iUnion.mp hu
    rw [direct_double] at hv
    by_cases hr : r.val < a
    · exact mem_iUnion.mpr ⟨⟨r.val,hr⟩,v,hv,rfl⟩
    · have hx : shiftCode a v ∈ shiftCode a '' directCodes A := ⟨v,hv,rfl⟩
      rw [shift_direct ha hA] at hx
      refine mem_iUnion.mpr ⟨⟨r.val-a,by have := r.isLt; omega⟩,_,hx,?_⟩
      rw [shift_add,Nat.sub_add_cancel (by omega)]
  · intro hu
    obtain ⟨r,v,hv,rfl⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨⟨r.val,by have := r.isLt; omega⟩,v,direct_double A ▸ hv,rfl⟩

theorem wordNat_missing {p a : ℕ} (hp : 1 < p) (w : Word p a)
    (miss : ∃ i, (w i).val+1 < p) : wordNat a w + 1 < p^a := by
  induction a with
  | zero => obtain ⟨i,_⟩ := miss; exact Fin.elim0 i
  | succ n ih =>
    let v : Word p n := fun i => w i.castSucc
    have hmain : p*(wordNat n v + 1) ≤ p*p^n :=
      Nat.mul_le_mul_left p (word_lt n v)
    change p*wordNat n v+(w (Fin.last n)).val+1 < _
    rw [pow_succ']
    by_cases hh : (w (Fin.last n)).val+1 < p
    · nlinarith only [hh,hmain]
    · obtain ⟨i,hi⟩ := miss
      have hv : ∃ j, (v j).val+1 < p := by
        by_cases hj : i.val < n
        · exact ⟨⟨i.val,hj⟩,hi⟩
        · have hj' : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
          exact (hh (hj' ▸ hi)).elim
      have hh' := Nat.mul_lt_mul_of_pos_left (ih v hv) (by omega : 0 < p)
      have hl := (w (Fin.last n)).isLt
      nlinarith only [hh',hl]

#print axioms card_join
#print axioms direct_double
#print axioms phase_double
#print axioms wordNat_missing

end
end CantorTransfers.LMP
