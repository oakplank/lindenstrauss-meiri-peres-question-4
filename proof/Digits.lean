import Mathlib.Analysis.Real.OfDigits
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! Digit tails on an arithmetic progression. All expansions are real mathlib expansions.
    These definitions allow either expansion of a terminating input number. -/

open Finset
open scoped BigOperators

namespace CantorTransfers

noncomputable def tail {p : ℕ} (u : ℕ → Fin p) (t : ℕ) : ℝ :=
  Real.ofDigits (fun h => u (t + h))

theorem digit_step {p : ℕ} (hp : 1 < p) (u : ℕ → Fin p) (t : ℕ) :
    (p : ℝ) * tail u t = ((u t).val : ℝ) + tail u (t+1) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  unfold tail
  rw [Real.ofDigits_eq_sum_add_ofDigits (fun h => u (t + h)) 1]
  simp only [sum_range_one, Real.ofDigitsTerm, Nat.add_zero, zero_add, pow_one]
  have hf : (fun i : ℕ => u (t + (i + 1))) = (fun i => u (t + 1 + i)) := by
    funext i
    exact congrArg u (by omega)
  rw [hf]
  field_simp

theorem digit_split {p : ℕ} (hp : 1 < p) (u : ℕ → Fin p) (t : ℕ) :
    ∃ b : ℤ, (p : ℝ)^t * Real.ofDigits u = (b : ℝ) + tail u t := by
  induction t with
  | zero => exact ⟨0, by simp [tail]⟩
  | succ t ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨(p : ℤ)*b + (u t).val, ?_⟩
    rw [pow_succ', mul_assoc, hb, mul_add, digit_step hp]
    push_cast
    ring

/-- A numeric bound on each future digit column controls the actual infinite tails. -/
theorem sum_tails_le {p : ℕ} (hp : 1 < p) (u : ℕ → Fin p)
    (r T J : ℕ) (B : ℝ) (hB : ∀ h : ℕ,
      ∑ j ∈ range J, ((u (r+j*T+h)).val : ℝ) ≤ B) :
    ∑ j ∈ range J, tail u (r+j*T) ≤ B / (p-1 : ℝ) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  let f (j h : ℕ) : ℝ := Real.ofDigitsTerm (fun i => u (r+j*T+i)) h
  have hf (j : ℕ) : Summable (f j) := Real.summable_ofDigitsTerm
  have hseries : HasSum (fun h => B / p * (p : ℝ)⁻¹ ^ h)
      (B / p * (1 - (p : ℝ)⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one (inv_nonneg.mpr hp0.le)
      (inv_lt_one_of_one_lt₀ hpR)).mul_left _
  have htotal : HasSum (fun h => ∑ j ∈ range J, f j h)
      (∑ j ∈ range J, tail u (r+j*T)) := by
    exact hasSum_sum fun j _ => (hf j).hasSum
  calc
    _ ≤ B / p * (1 - (p : ℝ)⁻¹)⁻¹ := by
      apply hasSum_le _ htotal hseries
      intro h
      change ∑ j ∈ range J, ((u (r+j*T+h)).val : ℝ) * ((p : ℝ)^(h+1))⁻¹ ≤ _
      rw [← sum_mul]
      calc
        _ ≤ B * ((p : ℝ)^(h+1))⁻¹ :=
          mul_le_mul_of_nonneg_right (hB h) (by positivity)
        _ = _ := by simp [pow_succ, div_eq_mul_inv]; ring
    _ = _ := by
      have := sub_pos.mpr hpR
      field

/-- A single digit tail with digits at most `d` is at most `d / (p - 1)`. -/
theorem ofDigits_le_of_digit_bound {p d : ℕ} (hp : 1 < p) (u : ℕ → Fin p)
    (hd : ∀ i, (u i).val ≤ d) : Real.ofDigits u ≤ (d : ℝ) / (p - 1 : ℝ) := by
  have hd' (i : ℕ) : ((u i).val : ℝ) ≤ d := by exact_mod_cast hd i
  simpa [tail] using sum_tails_le hp u 0 1 1 d (by simpa using hd')

/-- Any carries in the *actual* sum can only reduce its fractional part relative
    to the sum of all nonnegative fractional tails. -/
theorem sum_fract_le_tails {ι : Type*} {p : ℕ} (hp : 1 < p) (I : Finset ι)
    (u : ι → ℕ → Fin p) (t : ℕ) :
    Int.fract ((p : ℝ)^t * ∑ i ∈ I, Real.ofDigits (u i)) ≤
      ∑ i ∈ I, tail (u i) t := by
  classical
  choose b hb using fun i : ι => digit_split hp (u i) t
  have he : (p : ℝ)^t * (∑ i ∈ I, Real.ofDigits (u i)) =
      (↑(∑ i ∈ I, b i) : ℝ) + ∑ i ∈ I, tail (u i) t := by
    rw [mul_sum]
    simp_rw [hb]
    rw [sum_add_distrib]
    push_cast
    rfl
  rw [he, Int.fract_intCast_add]
  have hn : 0 ≤ ∑ i ∈ I, tail (u i) t :=
    sum_nonneg fun i _ => Real.ofDigits_nonneg _
  have hz := Int.floor_nonneg.mpr hn
  have hr : (0 : ℝ) ≤ (⌊∑ i ∈ I, tail (u i) t⌋ : ℤ) := by exact_mod_cast hz
  unfold Int.fract
  linarith

#print axioms digit_step
#print axioms digit_split
#print axioms sum_tails_le
#print axioms ofDigits_le_of_digit_bound
#print axioms sum_fract_le_tails

end CantorTransfers
