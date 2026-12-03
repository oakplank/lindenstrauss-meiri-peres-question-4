import LmpDimension
import MissingInterval

/-! Exact dimensions of base-q block alphabets inside a proper digit hull.
    This file uses the previously checked digit hull bound from the 4.10 proof. -/

open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace CantorTransfers.LMP
noncomputable section
open Classical

def alphabetCode {b q : ℕ} (e : Fin b → Fin q) (u : ℕ → Fin b) : ℝ :=
  Real.ofDigits (fun i => e (u i))

theorem first_alphabet_gap {b q : ℕ} (hq : 1 < q) (e : Fin b ↪ Fin q)
    (hmax : ∀ a, (e a).val ≤ q-2) {u v : ℕ → Fin b} {n : ℕ}
    (hpre : ∀ i < n, u i = v i) (hdiff : u n ≠ v n) :
    ((q:ℝ)-1)⁻¹ / (q:ℝ)^(n+1) ≤ |alphabetCode e u-alphabetCode e v| := by
  let U := fun i => e (u i)
  let V := fun i => e (v i)
  let T (w : ℕ → Fin q) := Real.ofDigits (fun i => w (i+(n+1)))
  let D := (q:ℝ)^(n+1)
  have hqR : (1:ℝ) < q := by exact_mod_cast hq
  have hD : 0 < D := by dsimp [D]; positivity
  have hqm : 0 < (q:ℝ)-1 := by linarith
  have hu' (w : ℕ → Fin b) :
      0 ≤ T (fun i => e (w i)) ∧ T (fun i => e (w i)) ≤ 1-((q:ℝ)-1)⁻¹ := by
    obtain ⟨hl,hr⟩ := CantorSums.digitSet_bounds (p:=q) (d:=q-2) hq
      (show T (fun i => e (w i)) ∈ CantorSums.digitSet q (q-2) from
        ⟨_,fun i => hmax (w (i+(n+1))),rfl⟩)
    refine ⟨hl,hr.trans_eq ?_⟩
    unfold CantorSums.hullLength
    rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat]
    field
  have hsum : ∑ i ∈ Finset.range n, Real.ofDigitsTerm U i =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm V i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Real.ofDigitsTerm,U,V,hpre i (Finset.mem_range.mp hi)]
  have split : D*(alphabetCode e u-alphabetCode e v) =
      ((U n).val:ℝ)-(V n).val + T U-T V := by
    change D*(Real.ofDigits U-Real.ofDigits V) = _
    rw [Real.ofDigits_eq_sum_add_ofDigits U (n+1),Real.ofDigits_eq_sum_add_ofDigits V (n+1),
        Finset.sum_range_succ,Finset.sum_range_succ,hsum]
    change D*((_ + ((U n).val:ℝ)*D⁻¹+D⁻¹*T U) -
        (_ + ((V n).val:ℝ)*D⁻¹+D⁻¹*T V)) = _
    field_simp [hD.ne']
    ring
  have hneq : (U n).val ≠ (V n).val :=
    fun h => hdiff (e.injective (Fin.ext h))
  have hh : ((q:ℝ)-1)⁻¹ ≤ |D*(alphabetCode e u-alphabetCode e v)| := by
    obtain h | h := lt_or_gt_of_ne hneq
    · have hh' : ((U n).val:ℝ) + 1 ≤ (V n).val := by exact_mod_cast Nat.succ_le_of_lt h
      refine le_trans ?_ (neg_le_abs _)
      linarith [split,(hu' u).2,(hu' v).1]
    · have hh' : ((V n).val:ℝ) + 1 ≤ (U n).val := by exact_mod_cast Nat.succ_le_of_lt h
      refine le_trans ?_ (le_abs_self _)
      linarith [split,(hu' v).2,(hu' u).1]
  rw [abs_mul,abs_of_pos hD,mul_comm D] at hh
  exact (div_le_iff₀ hD).mpr hh

private theorem first_diff {b : ℕ} {u v : ℕ → Fin b} (h : u ≠ v) :
    ∃ n, (∀ i < n, u i = v i) ∧ u n ≠ v n := by
  have hx : ∃ n, u n ≠ v n := by
    by_contra! hall
    exact h (funext hall)
  exact ⟨Nat.find hx,fun i hi => not_ne_iff.mp (Nat.find_min hx hi),Nat.find_spec hx⟩

theorem alphabet_dimension {b q : ℕ} (hb : 1 < b) (hq : 1 < q) (e : Fin b ↪ Fin q)
    (hmax : ∀ a, (e a).val ≤ q-2) {s : ℝ≥0} (hs : 0 < s)
    (hexp : (q:ℝ)^(s:ℝ) = b) : dimH (range (alphabetCode e)) = (s:ℝ≥0∞) := by
  let : NeZero b := ⟨by omega⟩
  have hbR : (1:ℝ) < b := by exact_mod_cast hb
  have hqR : (1:ℝ) < q := by exact_mod_cast hq
  have hqm : 0 < (q:ℝ)-1 := by linarith
  have hq0 : 0 < (q:ℝ) := by linarith
  have hb0 : 0 < (b:ℝ) := by linarith
  apply le_antisymm
  · let C (n : ℕ) (w : Fin n → Fin b) := {z : ℝ | ∃ u, (∀ i : Fin n, u i = w i) ∧
        z = alphabetCode e u}
    apply finite_cover_dimension (range (alphabetCode e)) s (fun n => Fin n → Fin b) C
        (A:=(b:ℝ)) (ρ:=(q:ℝ)⁻¹) (D:=1) hb0.le (inv_pos.mpr hq0)
        (inv_lt_one_of_one_lt₀ hqR) zero_le_one
    · rw [Real.inv_rpow hq0.le,hexp,mul_inv_cancel₀ hb0.ne']
    · apply Eventually.of_forall
      rintro n _ ⟨u,rfl⟩
      exact mem_iUnion.mpr ⟨fun i => u i, u,fun _ => rfl,rfl⟩
    · intro n w
      apply Metric.ediam_le_iff.mpr
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
      rw [edist_dist,Real.dist_eq,inv_pow]
      apply ENNReal.ofReal_le_ofReal
      apply Real.abs_ofDigits_sub_ofDigits_le
      intro i hi
      exact congrArg e ((hu ⟨i,hi⟩).trans (hv ⟨i,hi⟩).symm)
    · intro n
      simp
  · let c : ℝ≥0 := ⟨(q:ℝ)*((q:ℝ)-1),mul_nonneg hq0.le hqm.le⟩
    let K : ℝ≥0 := c^(s:ℝ)
    have hi : Function.Injective (alphabetCode e) := by
      intro u v he
      by_contra huv
      obtain ⟨n,hpre,hd⟩ := first_diff huv
      have h := first_alphabet_gap hq e hmax hpre hd
      rw [he,sub_self,abs_zero] at h
      exact (not_le_of_gt (by positivity)) h
    let f (x : ℝ) := Real.ofDigits (Function.invFun (alphabetCode e) x)
    have hf (u : ℕ → Fin b) : f (alphabetCode e u) = Real.ofDigits u := by
      dsimp only [f]
      rw [Function.leftInverse_invFun hi u]
    have hH : HolderOnWith K s f (range (alphabetCode e)) := by
      rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
      rw [hf,hf,edist_nndist,edist_nndist,← ENNReal.coe_rpow_of_nonneg _ s.coe_nonneg,
          ← ENNReal.coe_mul,ENNReal.coe_le_coe]
      apply NNReal.coe_le_coe.mp
      simp only [NNReal.coe_mul,NNReal.coe_rpow,← dist_nndist,K]
      by_cases huv : u = v
      · subst v
        simp only [dist_self]
        positivity
      obtain ⟨n,hpre,hd⟩ := first_diff huv
      have hgap := first_alphabet_gap hq e hmax hpre hd
      have hsmall : ((q:ℝ)^n)⁻¹ ≤ (c:ℝ)*dist (alphabetCode e u) (alphabetCode e v) := by
        rw [div_le_iff₀ (by positivity),pow_succ] at hgap
        change ((q:ℝ)^n)⁻¹ ≤ (q:ℝ)*((q:ℝ)-1)*_
        rw [Real.dist_eq,← one_div,div_le_iff₀ (by positivity)]
        rw [← one_div,div_le_iff₀ hqm] at hgap
        linarith only [hgap]
      rw [← Real.mul_rpow c.coe_nonneg dist_nonneg]
      refine (Real.abs_ofDigits_sub_ofDigits_le hpre).trans ?_
      have he : ((q:ℝ)^n)^(s:ℝ) = ((q:ℝ)^(s:ℝ))^n := by
        rw [← Real.rpow_natCast_mul hq0.le,mul_comm,Real.rpow_mul_natCast hq0.le]
      rw [← hexp,← he,← Real.inv_rpow (pow_nonneg hq0.le n)]
      exact Real.rpow_le_rpow (by positivity) hsmall s.coe_nonneg
    have hit : Icc (0:ℝ) 1 ⊆ f '' range (alphabetCode e) := by
      intro x hx
      obtain ⟨u,_,hu⟩ := Real.ofDigits_SurjOn (b:=b) hb hx
      exact ⟨_,⟨u,rfl⟩,(hf u).trans hu⟩
    have hI : dimH (Icc (0:ℝ) 1) = 1 := by
      rw [Real.dimH_of_nonempty_interior (by rw [interior_Icc]; exact ⟨1/2,by norm_num⟩)]
      simp
    have hd := (dimH_mono hit).trans (hH.dimH_image_le hs)
    rw [hI] at hd
    simpa only [one_mul] using
      (ENNReal.le_div_iff_mul_le (b:=(s:ℝ≥0∞))
        (Or.inl (ENNReal.coe_ne_zero.mpr hs.ne')) (Or.inl ENNReal.coe_ne_top)).mp hd

#print axioms first_alphabet_gap
#print axioms alphabet_dimension

end
end CantorTransfers.LMP
