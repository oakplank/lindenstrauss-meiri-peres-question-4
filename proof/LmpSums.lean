import LmpDimension

/-! A dimension estimate for the fractional parts of entire finite sums.
    The residue is chosen for each tuple of input strings. -/

open Finset Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace CantorTransfers.LMP
noncomputable section
open Classical

theorem digits_fract {p : ℕ} [NeZero p] {x : ℝ} (hx : 0 ≤ x) (t : ℕ) :
    Real.digits (Int.fract x) p t = Real.digits x p t := by
  have hc : (⌊x⌋₊:ℝ) = (⌊x⌋:ℤ) := by
    simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ)
      (Int.natCast_floor_eq_floor hx)
  have hrep : x*(p:ℝ)^(t+1) =
      Int.fract x*(p:ℝ)^(t+1)+((⌊x⌋₊*p^(t+1):ℕ):ℝ) := by
    push_cast
    rw [← add_mul,hc,Int.fract_add_floor]
  apply Fin.ext
  change ⌊Int.fract x*(p:ℝ)^(t+1)⌋₊ % p = ⌊x*(p:ℝ)^(t+1)⌋₊ % p
  rw [hrep,Nat.floor_add_natCast (mul_nonneg (Int.fract_nonneg _) (by positivity))]
  rw [Nat.add_mod,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_mod_left]
  simp

theorem zeros_of_few_nonzero {p : ℕ} [NeZero p] {T k : ℕ} (r : Fin T) {x : ℝ}
    (hx : 0 ≤ x)
    (h : ((range (4*k)).filter (fun j => Real.digits x p (r.val+j*T) ≠ 0)).card ≤ k) :
    3*k ≤ (univ.filter (fun j : Fin (4*k) => rowPrefix p T (4*k) (Int.fract x) j r = 0)).card := by
  let G (i : Fin (4*k)) := rowPrefix p T (4*k) (Int.fract x) i r = 0
  have he : (univ.filter (fun j : Fin (4*k) => ¬G j)).card ≤
      ((range (4*k)).filter (fun j => Real.digits x p (r.val+j*T) ≠ 0)).card := by
    apply Finset.card_le_card_of_injOn (fun j : Fin (4*k) => j.val)
    · intro j hj
      exact mem_filter.mpr ⟨mem_range.mpr j.isLt,by
        simpa only [G,rowPrefix,digits_fract hx,add_comm r.val] using (mem_filter.mp hj).2⟩
    · exact Fin.val_injective.injOn
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (4*k)))) G
  simp only [card_univ,Fintype.card_fin] at hsplit
  change 3*k ≤ (univ.filter G).card
  omega

def sumCode {ι : Type*} {p : ℕ} (H R : Finset ι) (u : ι → ℕ → Fin p) : ℝ :=
  (∑ i ∈ H, Real.ofDigits (u i)) + ∑ i ∈ R, Real.ofDigits (u i)

/-- This is one exponent for every collection of complete digit-sum sets subject
    to the two physical bounds. All shifts, individual input codes and carries
    are included. The lower cutoff may depend on the finite collection. -/
theorem sum_dimension_deficit {p T : ℕ} [NeZero p] (hp : 1 < p) (hT : 0 < T) :
    ∃ s : ℝ≥0, (s:ℝ) < 1 ∧ ∀ {ι : Type} (H R : Finset ι)
      (U : Set (ι → ℕ → Fin p)) (A : ℝ) (B : ι → ℕ → ℝ),
      (∀ᶠ k in atTop, (p:ℝ)*((4*k:ℕ)*A + ∑ i ∈ R, B i (4*k)/(p-1:ℝ)) ≤ (k:ℝ)) →
      (∀ u ∈ U, ∃ r : Fin T, ∀ j : ℕ, ∑ i ∈ H, tail (u i) (r.val+j*T) ≤ A) →
      (∀ u ∈ U, ∀ i ∈ R, ∀ r J h : ℕ, ∑ j ∈ range J,
        (((u i) (r+j*T+h)).val:ℝ) ≤ B i J) →
      dimH ((fun u => Int.fract (sumCode H R u)) '' U) ≤ (s:ℝ≥0∞) := by
  obtain ⟨s,hs,he⟩ := uniform_digit_deficit hp hT
  refine ⟨s,hs,?_⟩
  intro ι H R U A B hcost hh hb
  apply he
  · rintro _ ⟨u,_,rfl⟩
    exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  · filter_upwards [hcost] with k hk
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨r,hr⟩ := hh u hu
    refine ⟨r,zeros_of_few_nonzero r ?_ ?_⟩
    · exact add_nonneg (sum_nonneg fun _ _ => Real.ofDigits_nonneg _)
        (sum_nonneg fun _ _ => Real.ofDigits_nonneg _)
    · have hh' := actual_digit_bound hp H R u r.val T (4*k) A (fun i => B i (4*k))
        (fun j _ => hr j) (fun i hi h => hb u hu i hi r.val (4*k) h)
      exact_mod_cast hh'.trans hk

#print axioms digits_fract
#print axioms zeros_of_few_nonzero
#print axioms sum_dimension_deficit

end
end CantorTransfers.LMP
