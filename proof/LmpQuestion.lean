import LmpFamily
import LmpSums
import LmpCircle

/-! The exact circle question in Lindenstrauss–Meiri–Peres, Annals of
    Mathematics 149 (1999), §10, question 4. -/

open Set Finset Filter MeasureTheory
open scoped ENNReal Pointwise BigOperators Topology
namespace CantorTransfers.LMP
noncomputable section
open Classical

theorem sumset_mono {S : ℕ → Set CircleGroup} (h0 : ∀ i, 0 ∈ S i) :
    Monotone (fun n : ℕ => ∑ i ∈ range n,S i) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [sum_range_succ]
  intro x hx
  exact Set.mem_add.mpr ⟨x,hx,0,h0 n,add_zero _⟩

theorem zero_in_circle {p : ℕ} [NeZero p] {X : Set (Code p)} (h : (0:Code p) ∈ X) :
    0 ∈ circleCodes X := by
  refine ⟨0,h,?_⟩
  change toCircle (Real.ofDigits (0 : Code p)) = 0
  have he : Real.ofDigits (0:Code p) = 0 := by simp [Real.ofDigits,Real.ofDigitsTerm]
  rw [he]
  rfl

theorem quotient_sum {p : ℕ} (H R : Finset ℕ) (u : ℕ → Code p) :
    toCircle (Int.fract (sumCode H R u)) =
      (∑ i ∈ H,toCircle (Real.ofDigits (u i)))+∑ i ∈ R,toCircle (Real.ofDigits (u i)) := by
  unfold toCircle
  rw [AddCircle.coe_fract]
  change (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))) (_+_) = _
  rw [map_add,map_sum,map_sum]
  rfl

/-- A uniform exponent strictly smaller than one bounds the Hausdorff
    dimensions of every finite initial sum, for all prescribed dimensions. -/
theorem lmp_uniform_sharpness {p : ℕ} (hp : 1 < p) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioo 0 1) (hsum : Summable (fun i => d i/|Real.log (d i)|)) :
    ∃ (S : ℕ → Set CircleGroup) (s : ℝ≥0∞), s < 1 ∧
      (∀ i, IsCompact (S i) ∧ 0 ∈ S i ∧ (fun x : CircleGroup => p • x) '' S i = S i ∧
        dimH (S i) = ENNReal.ofReal (d i)) ∧
      ∀ n, dimH (∑ i ∈ range n,S i) ≤ s := by
  let _ : NeZero p := ⟨by omega⟩
  obtain ⟨N,T,X,m,A,hT,hX,hA,_hm,hb,hh,hr⟩ := exists_digit_family hp d hd hsum
  obtain ⟨s,hs,hu⟩ := sum_dimension_deficit hp hT
  let S i := circleCodes (X i)
  have h0 (i : ℕ) : 0 ∈ S i := zero_in_circle (hX i).2.2.1
  refine ⟨S,s,by exact_mod_cast hs,?_,?_⟩
  · intro i
    exact ⟨(hX i).1.image (circle_lipschitz.continuous.comp Real.continuous_ofDigits),h0 i,
      circle_code_invariant hp (hX i).2.1,(circle_code_dimension _).trans (hX i).2.2.2⟩
  intro n
  let shift : ℕ ↪ ℕ := addRightEmbedding N
  let R := (range n).map shift
  let U := admissibleInputs X
  let B (i J : ℕ) := (J:ℝ)/m (i-N)+2
  have hcost := residue_budget hp m A hA hb (range n)
  have hdigit := hu (range N) R U A B (by simpa [R,B,shift] using hcost) hh (by
    intro u hU i hi r J t
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    simpa [B,shift] using hr u hU j r J t)
  have him : (∑ i ∈ range (N+n),S i) ⊆
      toCircle '' ((fun u => Int.fract (sumCode (range N) R u)) '' U) := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := (Set.mem_finsetSum _ _ _).mp hx
    have hw (i : ℕ) : ∃ v ∈ X i, i<N+n → toCircle (Real.ofDigits v) = g i := by
      by_cases h : i<N+n
      · obtain ⟨v,hv,he⟩ := hg (mem_range.mpr h)
        exact ⟨v,hv,fun _ => he⟩
      · exact ⟨0,(hX i).2.2.1,fun hi => (h hi).elim⟩
    choose u hur hue using hw
    refine ⟨_,⟨u,hur,rfl⟩,?_⟩
    rw [quotient_sum,sum_range_add]
    apply congrArg₂ (·+·)
    · exact sum_congr rfl (fun i hi => hue i (by have := mem_range.mp hi; omega))
    · rw [sum_map]
      apply sum_congr rfl
      intro j hj
      change toCircle (Real.ofDigits (u (j+N))) = g (N+j)
      rw [hue (j+N) (by have := mem_range.mp hj; omega),Nat.add_comm j N]
  exact (dimH_mono (sumset_mono h0 (by omega : n ≤ N+n))).trans
    ((dimH_mono him).trans ((circle_lipschitz.dimH_image_le _).trans hdigit))

/-- The exact question, including existence of the limit in the usual circle.
    The indexing starts at zero, so range n contains the first n summands. -/
theorem lmp_question_four {p : ℕ} (hp : 1 < p) (d : ℕ → ℝ)
    (hd : ∀ i, 0 < d i ∧ d i < 1) (hs : Summable (fun i => d i/|Real.log (d i)|)) :
    ∃ (S : ℕ → Set (AddCircle (1:ℝ))) (L : ℝ≥0∞), L < 1 ∧
      (∀ i, IsClosed (S i) ∧ (fun x : AddCircle (1:ℝ) => p • x) '' S i = S i ∧
        dimH (S i) = ENNReal.ofReal (d i)) ∧
      Tendsto (fun n : ℕ => dimH (∑ i ∈ range n, S i)) atTop (𝓝 L) := by
  obtain ⟨S,s,hlt,hS,hbound⟩ := lmp_uniform_sharpness hp d hd hs
  let f (n : ℕ) := dimH (∑ i ∈ range n,S i)
  have hm : Monotone f := fun i j h => dimH_mono (sumset_mono (fun k => (hS k).2.1) h)
  exact ⟨S,⨆ n, f n,(iSup_le hbound).trans_lt hlt,
    fun i => ⟨(hS i).1.isClosed,(hS i).2.2⟩,tendsto_atTop_iSup hm⟩

#print axioms lmp_uniform_sharpness
#print axioms lmp_question_four

end
end CantorTransfers.LMP
