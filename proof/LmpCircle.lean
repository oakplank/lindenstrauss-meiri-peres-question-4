import LmpShift
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-! Pass from the actual real digit sums to the usual circle, with its
    quotient metric. Two half intervals suffice even at the identified endpoints. -/

open Set MeasureTheory
open scoped ENNReal Pointwise BigOperators
namespace CantorTransfers.LMP
noncomputable section
open Classical

abbrev CircleGroup := AddCircle (1:ℝ)
def toCircle (x : ℝ) : CircleGroup := x

theorem circle_lipschitz : LipschitzWith 1 toCircle := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  exact QuotientAddGroup.norm_mk_le_norm

theorem circle_half_dimension {S : Set ℝ} {l : ℝ} (h : S ⊆ Icc l (l+1/2)) :
    dimH (toCircle '' S) = dimH S := by
  let f (x : S) := toCircle x.val
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (toCircle (x:ℝ)) (toCircle (y:ℝ)) = dist (x:ℝ) (y:ℝ)
    rw [dist_eq_norm,Real.dist_eq]
    change ‖(((x:ℝ)-(y:ℝ):ℝ):CircleGroup)‖ = |(x:ℝ)-(y:ℝ)|
    apply (AddCircle.norm_coe_eq_abs_iff (p:=1) (by norm_num)).mpr
    have hx := h x.property
    have hy := h y.property
    rw [abs_one,abs_le]
    exact ⟨by linarith [hx.1,hy.2],by linarith [hy.1,hx.2]⟩
  have he : f '' univ = toCircle '' S := by
    ext x
    constructor
    · rintro ⟨y,_,rfl⟩
      exact ⟨y.val,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,mem_univ _,rfl⟩
  have hs : dimH S = dimH (univ:Set S) := by
    simpa only [image_univ,Subtype.range_coe] using
      (isometry_subtype_coe (s:=S)).dimH_image univ
  rw [← he,hf.dimH_image,hs]

theorem circle_dimension {S : Set ℝ} (h : S ⊆ Icc 0 1) : dimH (toCircle '' S) = dimH S := by
  let A := S ∩ Icc 0 (1/2)
  let B := S ∩ Icc (1/2) 1
  have he : S = A ∪ B := by
    ext x
    constructor
    · intro hx
      obtain hh | hh := le_total x (1/2)
      · exact Or.inl ⟨hx,(h hx).1,hh⟩
      · exact Or.inr ⟨hx,hh,(h hx).2⟩
    · exact fun z => z.elim (fun ha => ha.1) (fun hb => hb.1)
  have ha : A ⊆ Icc 0 (0+1/2) := by simpa only [zero_add] using (inter_subset_right (s:=S) (t:=Icc 0 (1/2)))
  have hb : B ⊆ Icc (1/2) (1/2+1/2) := by norm_num; exact inter_subset_right
  rw [he,image_union,dimH_union,dimH_union,circle_half_dimension ha,circle_half_dimension hb]

def circleCodes {p : ℕ} (U : Set (Code p)) : Set CircleGroup :=
  (fun u => toCircle (Real.ofDigits u)) '' U

theorem circle_code_dimension {p : ℕ} (U : Set (Code p)) :
    dimH (circleCodes U) = dimH (Real.ofDigits '' U) := by
  rw [show circleCodes U = toCircle '' (Real.ofDigits '' U) from (image_image ..).symm]
  apply circle_dimension
  rintro _ ⟨u,_,rfl⟩
  exact ⟨Real.ofDigits_nonneg _,Real.ofDigits_le_one _⟩

theorem circle_code_shift {p : ℕ} (hp : 1 < p) (u : Code p) :
    p • toCircle (Real.ofDigits u) = toCircle (Real.ofDigits (shiftCode 1 u)) := by
  have he := digit_step hp u 0
  have h : (p:ℝ)*Real.ofDigits u = ((u 0).val:ℝ)+Real.ofDigits (shiftCode 1 u) := by
    simp only [tail,Nat.zero_add] at he
    exact he
  have hz : toCircle ((u 0).val:ℝ) = 0 := (AddCircle.coe_eq_zero_iff 1).mpr
    ⟨((u 0).val:ℤ),by simp⟩
  change p • ((Real.ofDigits u:ℝ):CircleGroup) = _
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,h,AddCircle.coe_add]
  change toCircle ((u 0).val:ℝ)+toCircle (Real.ofDigits (shiftCode 1 u)) = _
  rw [hz,zero_add]

theorem circle_code_invariant {p : ℕ} (hp : 1 < p) {U : Set (Code p)}
    (hu : shiftCode 1 '' U = U) : (fun x : CircleGroup => p • x) '' circleCodes U = circleCodes U := by
  calc
    _ = (fun u => toCircle (Real.ofDigits (shiftCode 1 u))) '' U := by
      rw [circleCodes,image_image]
      exact congrArg (fun f : Code p → CircleGroup => f '' U) (funext (circle_code_shift hp))
    _ = circleCodes (shiftCode 1 '' U) := by rw [circleCodes,image_image]
    _ = _ := by rw [hu]

#print axioms circle_dimension
#print axioms circle_code_dimension
#print axioms circle_code_invariant

end
end CantorTransfers.LMP
