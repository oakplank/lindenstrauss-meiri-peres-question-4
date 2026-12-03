import Digits

/-! From actual carries to a uniform deficit in the number of possible words.
    Four equal batches give a strict bound in every integer base p ≥ 2. -/

open Finset
open scoped BigOperators
namespace CantorTransfers.LMP
noncomputable section
open Classical

theorem digit_small {p : ℕ} [NeZero p] {z : ℝ} (hz : 0 ≤ z) (t : ℕ)
    (hf : (p:ℝ)*Int.fract ((p:ℝ)^t*z) < 1) : Real.digits z p t = 0 := by
  let a := (p:ℝ)^t * z
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hcast : (⌊a⌋₊ : ℝ) = (⌊a⌋ : ℤ) := by
    simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ)
      (Int.natCast_floor_eq_floor ha)
  have heu : a = (⌊a⌋₊ : ℝ) + Int.fract a := by rw [hcast]; unfold Int.fract; ring
  have hrep : z*(p:ℝ)^(t+1) =
      ((p*⌊a⌋₊:ℕ):ℝ) + (p:ℝ)*Int.fract a := by
    push_cast
    rw [show z*(p:ℝ)^(t+1) = p*a by dsimp [a]; ring, ← mul_add, ← heu]
  have hnat : ⌊z*(p:ℝ)^(t+1)⌋₊ = p*⌊a⌋₊ := by
    rw [hrep]
    apply Nat.floor_eq_on_Ico
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Int.fract_nonneg _))
    · exact add_lt_add_of_le_of_lt le_rfl hf
  apply Fin.ext
  change ⌊z*(p:ℝ)^(t+1)⌋₊ % p = 0
  rw [hnat,Nat.mul_mod_right]

/-- A sum over true fractional parts bounds the count of nonzero canonical digits. -/
theorem bad_count_le {p : ℕ} [NeZero p] {z : ℝ} (hz : 0 ≤ z) (r T J : ℕ) :
    ((range J).filter (fun j => Real.digits z p (r+j*T) ≠ 0)).card ≤
      (p:ℝ)*∑ j ∈ range J, Int.fract ((p:ℝ)^(r+j*T)*z) := by
  let I := (range J).filter (fun j => Real.digits z p (r+j*T) ≠ 0)
  change (I.card : ℝ) ≤ _
  have hpos (j : ℕ) : 0 ≤ (p:ℝ)*Int.fract ((p:ℝ)^(r+j*T)*z) :=
    mul_nonneg (by positivity) (Int.fract_nonneg _)
  calc
    _ = ∑ _j ∈ I, (1:ℝ) := by simp
    _ ≤ ∑ j ∈ I, (p:ℝ)*Int.fract ((p:ℝ)^(r+j*T)*z) := by
      apply sum_le_sum
      intro j hj
      exact le_of_not_gt fun h => (mem_filter.mp hj).2 (digit_small hz _ h)
    _ ≤ ∑ j ∈ range J, (p:ℝ)*Int.fract ((p:ℝ)^(r+j*T)*z) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun j _ _ => hpos j)
    _ = _ := (mul_sum ..).symm

/-- Every input in the head is small on the protected class. The tail
    inputs can instead be bounded one column at a time, by their actual digits. -/
theorem actual_digit_bound {ι : Type*} {p : ℕ} [NeZero p] (hp : 1 < p)
    (head rest : Finset ι) (u : ι → ℕ → Fin p) (r T J : ℕ)
    (A : ℝ) (B : ι → ℝ)
    (hh : ∀ j ∈ range J, ∑ i ∈ head, tail (u i) (r+j*T) ≤ A)
    (hb : ∀ i ∈ rest, ∀ h : ℕ, ∑ j ∈ range J,
        (((u i) (r+j*T+h)).val : ℝ) ≤ B i) :
    let z := (∑ i ∈ head, Real.ofDigits (u i)) + ∑ i ∈ rest, Real.ofDigits (u i)
    (((range J).filter (fun j => Real.digits z p (r+j*T) ≠ 0)).card : ℝ) ≤
      p*((J:ℝ)*A + ∑ i ∈ rest, B i/(p-1:ℝ)) := by
  dsimp only
  let X := ∑ i ∈ head, Real.ofDigits (u i)
  let Y := ∑ i ∈ rest, Real.ofDigits (u i)
  have hn : 0 ≤ X+Y := add_nonneg (sum_nonneg fun _ _ => Real.ofDigits_nonneg _)
    (sum_nonneg fun _ _ => Real.ofDigits_nonneg _)
  apply (bad_count_le (p:=p) hn r T J).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
  have per (j : ℕ) (hj : j ∈ range J) :
      Int.fract ((p:ℝ)^(r+j*T)*(X+Y)) ≤
        A + ∑ i ∈ rest, tail (u i) (r+j*T) := by
    rw [mul_add]
    have hpA := sum_fract_le_tails hp head u (r+j*T)
    have hpB := sum_fract_le_tails hp rest u (r+j*T)
    exact (Int.fract_add_le _ _).trans (add_le_add (hpA.trans (hh j hj)) hpB)
  calc
    _ ≤ ∑ j ∈ range J, (A + ∑ i ∈ rest, tail (u i) (r+j*T)) := sum_le_sum per
    _ = (J:ℝ)*A + ∑ i ∈ rest, ∑ j ∈ range J, tail (u i) (r+j*T) := by
      rw [sum_add_distrib,sum_comm (s:=range J) (t:=rest)]
      simp
    _ ≤ _ := add_le_add le_rfl (sum_le_sum fun i hi => sum_tails_le hp _ _ _ _ _ (hb i hi))

/-- The exact weighted word bound. Each protected good letter receives weight two. -/
theorem weighted_word_count {A : Type*} [Fintype A] (good : A → Prop) [DecidablePred good]
    (J h : ℕ) :
    ((univ : Finset (Fin J → A)).filter (fun v =>
        h ≤ (univ.filter fun i => good (v i)).card)).card * 2^h ≤
      ((Fintype.card A) + (univ.filter good).card)^J := by
  classical
  let w (a : A) : ℕ := if good a then 2 else 1
  let S := (univ : Finset (Fin J → A)).filter fun v =>
      h ≤ (univ.filter fun i => good (v i)).card
  have hletter : ∑ a, w a = Fintype.card A + (univ.filter good).card := by
    have h1 (a : A) : w a = 1 + if good a then 1 else 0 := by
      by_cases hh : good a <;> simp [w,hh]
    simp_rw [h1]
    rw [sum_add_distrib]
    simp [Finset.sum_boole]
  have hweight (v : Fin J → A) :
      ∏ i, w (v i) = 2^(univ.filter fun i => good (v i)).card := by
    change (∏ i, (if good (v i) then 2 else 1)) = _
    rw [← Finset.prod_filter]
    simp
  calc
    _ = ∑ _v ∈ S, 2^h := by simp [S]
    _ ≤ ∑ v ∈ S, ∏ i, w (v i) := by
      apply sum_le_sum
      intro v hv
      rw [hweight]
      exact Nat.pow_le_pow_right (by decide) (mem_filter.mp hv).2
    _ ≤ ∑ v : Fin J → A, ∏ i, w (v i) :=
      sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [← Fintype.sum_pow, hletter]

abbrev RowWord (p T J : ℕ) := Fin J → Fin T → Fin p

def phaseWords (p T J h : ℕ) [NeZero p] (r : Fin T) : Finset (RowWord p T J) :=
  univ.filter fun v => h ≤ (univ.filter fun j => v j r = 0).card

def coveredWords (p T J h : ℕ) [NeZero p] : Finset (RowWord p T J) :=
  univ.biUnion (phaseWords p T J h)

theorem quarter_count (p T k : ℕ) [NeZero p] :
    (coveredWords p T (4*k) (3*k)).card * 8^k ≤ T*((p^T+p^(T-1))^4)^k := by
  have hrow (r : Fin T) :
      (univ.filter fun a : Fin T → Fin p => a r = 0).card = p^(T-1) := by
    simpa using Fintype.card_filter_piFinset_const_eq_of_mem
      (univ : Finset (Fin p)) r (mem_univ (0:Fin p))
  have hone (r : Fin T) :
      (phaseWords p T (4*k) (3*k) r).card * 8^k ≤ ((p^T+p^(T-1))^4)^k := by
    have h := weighted_word_count (fun a : Fin T → Fin p => a r = 0) (4*k) (3*k)
    have hh : (Fintype.card (Fin T → Fin p) +
        ((univ : Finset (Fin T → Fin p)).filter fun a => a r = 0).card) ^ (4*k) =
        ((p^T+p^(T-1))^4)^k := by rw [hrow r]; simp [pow_mul]
    apply le_trans _ hh.le
    simpa [phaseWords,pow_mul] using h
  calc
    _ ≤ (∑ r, (phaseWords p T (4*k) (3*k) r).card) * 8^k :=
      Nat.mul_le_mul_right _ (card_biUnion_le)
    _ ≤ ∑ _r : Fin T, ((p^T+p^(T-1))^4)^k := by
      rw [sum_mul]
      exact sum_le_sum fun r _ => hone r
    _ = _ := by simp

theorem strict_ratio {p T : ℕ} (hp : 2 ≤ p) (hT : 0 < T) :
    (p^T+p^(T-1))^4 < 8*(p^T)^4 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
  simp only [Nat.succ_sub_one, pow_succ (n:=t)]
  have he : p^t*p+p^t = p^t*(p+1) := by ring
  rw [he,mul_pow,mul_pow]
  have hbase : (p+1)^4 < 8*p^4 := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hp
    ring_nf
    omega
  calc
    (p^t)^4 * (p+1)^4 < (p^t)^4 * (8*p^4) :=
      Nat.mul_lt_mul_of_pos_left hbase (by positivity)
    _ = _ := by ring

#print axioms digit_small
#print axioms bad_count_le
#print axioms actual_digit_bound
#print axioms weighted_word_count
#print axioms quarter_count
#print axioms strict_ratio

end
end CantorTransfers.LMP
