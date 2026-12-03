import LmpExact
import Mathlib.Data.Nat.Prime.Infinite

/-! Finite sums of the sharpness weight allow the sparse periods to be
    chosen with a common bound on every partial sum of their reciprocals. -/

open Set Filter
open scoped BigOperators Topology
namespace CantorTransfers.LMP
noncomputable section
open Classical

def dimensionWeight (d : ℝ) := d/|Real.log d|

theorem dimensionWeight_pos {d : ℝ} (h : d ∈ Ioo 0 1) : 0 < dimensionWeight d :=
  div_pos h.1 (abs_pos.mpr (Real.log_neg h.1 h.2).ne)

theorem dimensionWeight_mono {x y : ℝ} (hx : 0 < x) (hy : y < 1) (hxy : x ≤ y) :
    dimensionWeight x ≤ dimensionWeight y := by
  have hy' := hx.trans_le hxy
  rw [dimensionWeight,dimensionWeight,abs_of_neg (Real.log_neg hx (hxy.trans_lt hy)),
    abs_of_neg (Real.log_neg hy' hy)]
  exact div_le_div₀ hy'.le hxy (neg_pos.mpr (Real.log_neg hy' hy))
    (neg_le_neg (Real.log_le_log hx hxy))

def rowPeriod (p : ℕ) (d : ℝ) : ℕ := ⌊(-Real.log d)/(2*d*Real.log p)⌋₊

theorem rowPeriod_bounds {p : ℕ} (hp : 1 < p) {d : ℝ} (hd : 0 < d)
    (hhalf : d ≤ 1/2) (hsmall : 2*Real.log p ≤ -Real.log d) :
    1 < rowPeriod p d ∧ d ≤ Real.log (rowPeriod p d+1:ℕ)/((rowPeriod p d:ℝ)*Real.log p) ∧
      (1:ℝ)/rowPeriod p d ≤ (4*Real.log p)*dimensionWeight d := by
  have hl := Real.log_pos (show (1:ℝ)<p by exact_mod_cast hp)
  have hden : 0 < 2*d*Real.log p := by positivity
  have hdlog := Real.log_neg hd (by linarith)
  let x := (-Real.log d)/(2*d*Real.log p)
  let m := rowPeriod p d
  have hx : 0 < x := div_pos (neg_pos.mpr hdlog) hden
  have hm : (m:ℝ) ≤ x := Nat.floor_le hx.le
  have hlt : x < (m:ℝ)+1 := Nat.lt_floor_add_one x
  have hge : 1/d ≤ x := by
    apply (div_le_div_iff₀ hd hden).mpr
    nlinarith [mul_le_mul_of_nonneg_right hsmall hd.le]
  have hm2 : 2 ≤ m := Nat.le_floor (show (2:ℝ) ≤ x from
    le_trans ((le_div_iff₀ hd).mpr (by linarith)) hge)
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2' : (2:ℝ) ≤ m := by exact_mod_cast hm2
  have hlog := Real.log_le_log (one_div_pos.mpr hd) (hge.trans hlt.le)
  rw [one_div,Real.log_inv] at hlog
  refine ⟨hm2,?_,?_⟩
  · change d ≤ Real.log ((m+1:ℕ):ℝ)/((m:ℝ)*Real.log p)
    rw [le_div_iff₀ (mul_pos hmpos hl),Nat.cast_add_one]
    have hmul := (le_div_iff₀ hden).mp hm
    nlinarith
  · calc
      _ ≤ 2/x := (div_le_div_iff₀ hmpos hx).mpr (by linarith)
      _ = _ := by
        rw [dimensionWeight,abs_of_neg hdlog]
        dsimp only [x]
        field_simp
        ring

theorem exists_sparse_periods {p : ℕ} (hp : 1 < p) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Ioo 0 1) (hs : Summable (fun i => dimensionWeight (d i))) :
    ∃ N : ℕ, ∃ m : ℕ → ℕ, (∀ j, 1 < m j ∧
      d (j+N) ≤ Real.log (m j+1:ℕ)/((m j:ℝ)*Real.log p)) ∧
      ∀ F : Finset ℕ, ∑ i ∈ F, (1:ℝ)/m i ≤ ((p:ℝ)-1)/(32*p) := by
  have hpR : (1:ℝ)<p := by exact_mod_cast hp
  have hl := Real.log_pos hpR
  let ε := ((p:ℝ)^2)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεh : ε ≤ 1/2 := by
    rw [show ε = 1/(p:ℝ)^2 by simp [ε,one_div],div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)]
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  have hεlog : -Real.log ε = 2*Real.log p := by simp [ε,Real.log_pow]
  have hf := (tendsto_order.mp hs.tendsto_atTop_zero).2 _
    (dimensionWeight_pos (show ε ∈ Ioo 0 1 from ⟨hε,by linarith⟩))
  obtain ⟨N₁,h₁⟩ := eventually_atTop.mp hf
  let bound := ((p:ℝ)-1)/(32*p)
  have hbound : 0 < bound := div_pos (sub_pos.mpr hpR) (by positivity)
  have htail := (tendsto_order.mp (tendsto_sum_nat_add (fun i => dimensionWeight (d i)))).2 _
    (div_pos hbound (by positivity : 0 < 4*Real.log p))
  obtain ⟨N₂,h₂⟩ := eventually_atTop.mp htail
  let N := max N₁ N₂
  let m j := rowPeriod p (d (j+N))
  have hrow (j : ℕ) := by
    have hsmall : d (j+N) < ε := by
      by_contra! hh
      exact (not_le_of_gt (h₁ (j+N) (by dsimp [N]; omega)))
        (dimensionWeight_mono hε (hd _).2 hh)
    apply rowPeriod_bounds hp (hd (j+N)).1 (hsmall.le.trans hεh)
    rw [← hεlog]
    exact neg_le_neg (Real.log_le_log (hd _).1 hsmall.le)
  refine ⟨N,m,fun j => ⟨(hrow j).1,(hrow j).2.1⟩,?_⟩
  intro F
  have hsum := (summable_nat_add_iff N).mpr hs
  calc
    _ ≤ ∑ i ∈ F, (4*Real.log p)*dimensionWeight (d (i+N)) :=
      Finset.sum_le_sum (fun i _ => (hrow i).2.2)
    _ = (4*Real.log p)* ∑ i ∈ F, dimensionWeight (d (i+N)) := (Finset.mul_sum ..).symm
    _ ≤ (4*Real.log p)* ∑' i, dimensionWeight (d (i+N)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hsum.sum_le_tsum F (fun _ _ => (dimensionWeight_pos (hd _)).le)
    _ ≤ bound := by
      have ht := (lt_div_iff₀ (by positivity : 0 < 4*Real.log p)).mp (h₂ N (le_max_right ..))
      linarith

def risingPrime (K : ℕ → ℕ) : ℕ → ℕ
  | 0 => (Nat.exists_infinite_primes (K 0+1)).choose
  | j+1 => (Nat.exists_infinite_primes (max (risingPrime K j+1) (K (j+1)+1))).choose

theorem risingPrime_bounds (K : ℕ → ℕ) :
    StrictMono (risingPrime K) ∧ ∀ j, K j < risingPrime K j ∧ (risingPrime K j).Prime := by
  constructor
  · apply strictMono_nat_of_lt_succ
    intro j
    exact (le_max_left ..).trans (Nat.exists_infinite_primes
      (max (risingPrime K j+1) (K (j+1)+1))).choose_spec.1
  · intro j
    cases j with
    | zero => exact (Nat.exists_infinite_primes (K 0+1)).choose_spec
    | succ j =>
      have hs := (Nat.exists_infinite_primes (max (risingPrime K j+1) (K (j+1)+1))).choose_spec
      exact ⟨(le_max_right ..).trans hs.1,hs.2⟩

/-- The finitely many head periods can be large and pairwise coprime, whatever
    the individual prescribed dimensions below one. -/
theorem exists_head_periods (H : ℕ) (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Ioo 0 1) :
    ∃ a : ℕ → ℕ, Pairwise (Function.onFun Nat.Coprime a) ∧
      ∀ i, H < a i ∧ d i ≤ ((a i-H:ℕ):ℝ)/(a i:ℝ) := by
  let K i := max H ⌈(H:ℝ)/(1-d i)⌉₊
  obtain ⟨hmono,hA⟩ := risingPrime_bounds K
  let a := risingPrime K
  refine ⟨a,?_,?_⟩
  · intro i j hij
    exact (Nat.coprime_primes (hA i).2 (hA j).2).mpr (hmono.injective.ne hij)
  · intro i
    have hHi : H < a i := (Nat.le_max_left ..).trans_lt (hA i).1
    have hceil : ⌈(H:ℝ)/(1-d i)⌉₊ < a i := (Nat.le_max_right ..).trans_lt (hA i).1
    have hh := (Nat.le_ceil ((H:ℝ)/(1-d i))).trans_lt (show (⌈(H:ℝ)/(1-d i)⌉₊:ℝ) < a i
      by exact_mod_cast hceil)
    have hprod := (div_lt_iff₀ (by linarith [(hd i).2])).mp hh
    refine ⟨hHi,?_⟩
    rw [Nat.cast_sub hHi.le,le_div_iff₀ (by exact_mod_cast (by omega : 0 < a i))]
    linarith

#print axioms rowPeriod_bounds
#print axioms exists_sparse_periods
#print axioms exists_head_periods

end
end CantorTransfers.LMP
