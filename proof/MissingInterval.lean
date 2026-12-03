import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Tactic

/-!
# Null sums of digit Cantor sets

Formalization for Jacob Branch (@oakplank), developed by OpenAI Codex.
The main measure lemma is `volume_zero_of_missing_interval`.
The full set of positive null scales is a dense Gδ under the hypotheses of
`denseGdelta_null_digitSum`. The normalized middle-thirds and middle-fourths
case is `denseGdelta_null_centralSum`.
-/

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace CantorSums

/-! ## Density points and a missing fractional interval -/

/-- If arbitrarily large real frequencies send every point of a set outside the
same nonempty interval of fractional parts, its Lebesgue outer measure is zero. -/
theorem volume_zero_of_missing_interval (F : Set ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hmiss : ∀ R : ℝ, ∃ t ≥ R, ∀ z ∈ F, Int.fract (t * z) ∉ Ioo a b) :
    volume F = 0 := by
  by_contra hF
  let c := (a + b) / 2
  let r := (b - a) / 4
  have hr : 0 < r := by dsimp [r]; linarith
  have hc₀ : 0 ≤ c := by dsimp [c]; linarith
  have hc₁ : c ≤ 1 := by dsimp [c]; linarith
  obtain ⟨x, _, hden⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hF
    (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume F (1 / r))
  -- Put the small ball strictly inside the gap in the period containing x.
  let j (t : ℝ) : ℤ := ⌊t * x⌋
  let w (t : ℝ) := ((j t : ℝ) + c) / t
  have hradius : Tendsto (fun t : ℝ => r / t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.const_div_atTop r,
      (eventually_gt_atTop (0 : ℝ)).mono (fun t ht => div_pos hr ht)⟩
  have hnear : ∀ᶠ t in atTop, x ∈ closedBall (w t) ((1 / r) * (r / t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hscale : 1 / r * (r / t) = 1 / t := by field_simp [hr.ne', ht.ne']
    rw [hscale, Real.closedBall_eq_Icc]
    change ((j t : ℝ) + c) / t - 1 / t ≤ x ∧ x ≤ ((j t : ℝ) + c) / t + 1 / t
    rw [← sub_div, ← add_div, div_le_iff₀ ht, le_div_iff₀ ht, mul_comm x t]
    have hlo : (j t : ℝ) ≤ t * x := Int.floor_le _
    have hhi : t * x < (j t : ℝ) + 1 := Int.lt_floor_add_one _
    constructor <;> linarith
  -- The density ratio must eventually be positive in all of these balls.
  have hlim := hden w (fun t : ℝ => r / t) hradius hnear
  have hpos := hlim.eventually (Ioi_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hpos.and (eventually_gt_atTop (0 : ℝ)))
  obtain ⟨t, htR, havoid⟩ := hmiss R
  obtain ⟨hpositive, ht⟩ := hR t htR
  -- At a missing frequency the same ball contains no point of F.
  have hempty : F ∩ closedBall (w t) (r / t) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hzF, hz⟩
    rw [Real.closedBall_eq_Icc] at hz
    change ((j t : ℝ) + c) / t - r / t ≤ z ∧ z ≤ ((j t : ℝ) + c) / t + r / t at hz
    rw [← sub_div, ← add_div, div_le_iff₀ ht, le_div_iff₀ ht, mul_comm z t] at hz
    have hin : t * z - (j t : ℝ) ∈ Ioo a b := by
      obtain ⟨hlo, hhi⟩ := hz
      dsimp [c, r] at hlo hhi
      constructor <;> linarith
    have hfloor : ⌊t * z⌋ = j t :=
      Int.floor_eq_iff.mpr ⟨by linarith [hin.1], by linarith [hin.2]⟩
    exact havoid z hzF (by simpa [Int.fract, hfloor] using hin)
  change 0 < volume (F ∩ closedBall (w t) (r / t)) / volume (closedBall (w t) (r / t)) at hpositive
  simp [hempty] at hpositive

/-- A bounded range of frequencies can omit a common arc on an interval
of positive length. The interval here works for every real t between 0 and B. -/
theorem bounded_frequencies_control (B : ℝ) (hB : 0 < B) :
    ∃ F : Set ℝ, 0 < volume F ∧
      ∀ t ∈ Icc 0 B, ∀ z ∈ F, Int.fract (t * z) ≤ 1 / 2 := by
  refine ⟨Icc 0 ((1 / 2) / B), ?_, ?_⟩
  · rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_pos]
    positivity
  · intro t ht z hz
    have hlo := mul_nonneg ht.1 hz.1
    have hhi : t * z ≤ 1 / 2 := calc
      t * z ≤ B * ((1 / 2) / B) := mul_le_mul ht.2 hz.2 hz.1 hB.le
      _ = 1 / 2 := by field_simp
    rwa [Int.fract_eq_self.mpr ⟨hlo, by linarith⟩]

/-! ## Infinite digit expansions and absolute resonance -/

/-- Real numbers with a base-p expansion whose digits are at most d.
The first digit in mathlib's expansion has weight 1/p. -/
def digitSet (p d : ℕ) : Set ℝ :=
  {x | ∃ u : ℕ → Fin p, (∀ i, (u i).val ≤ d) ∧ Real.ofDigits u = x}

noncomputable def hullLength (p d : ℕ) : ℝ := (d : ℝ) / ((p : ℝ) - 1)

/-- The set of all x + scale * y with x and y in the two digit sets. -/
def digitSum (p d q e : ℕ) (scale : ℝ) : Set ℝ :=
  {z | ∃ x ∈ digitSet p d, ∃ y ∈ digitSet q e, x + scale * y = z}

theorem digitSet_bounds {p d : ℕ} (hp : 1 < p) {x : ℝ} (hx : x ∈ digitSet p d) :
    x ∈ Icc 0 (hullLength p d) := by
  obtain ⟨u, hu, rfl⟩ := hx
  refine ⟨Real.ofDigits_nonneg _, ?_⟩
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hp₀ : (0 : ℝ) < p := by linarith
  have hsum := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hp₀.le)
    (inv_lt_one_of_one_lt₀ hpR)).mul_left ((d : ℝ) / p)
  calc
    Real.ofDigits u ≤ ∑' i : ℕ, (d : ℝ) / p * (p : ℝ)⁻¹ ^ i := by
      exact Real.summable_ofDigitsTerm.tsum_mono hsum.summable fun i => calc
        Real.ofDigitsTerm u i ≤ (d : ℝ) * ((p : ℝ) ^ (i + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hu i) (by positivity)
        _ = (d : ℝ) / p * (p : ℝ)⁻¹ ^ i := by simp [pow_succ, div_eq_mul_inv]; ring
    _ = (d : ℝ) / p * (1 - (p : ℝ)⁻¹)⁻¹ := hsum.tsum_eq
    _ = hullLength p d := by
      unfold hullLength
      have := sub_pos.mpr hpR
      field

private theorem ofDigits_shift_one {p : ℕ} (hp : 1 < p) (u : ℕ → Fin p) :
    (p : ℝ) * Real.ofDigits u = (u 0).val + Real.ofDigits (fun i => u (i + 1)) := by
  conv_lhs => rw [Real.ofDigits_eq_sum_add_ofDigits u 1]
  have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, zero_add, pow_one]
  field_simp

/-- Multiplication by a power of the base removes a finite digit prefix.
The prefix becomes an integer and the tail is in the same digit set. -/
theorem digitSet_shift {p d : ℕ} (hp : 1 < p) {x : ℝ} (hx : x ∈ digitSet p d) (k : ℕ) :
    ∃ j : ℤ, ∃ u ∈ digitSet p d, (p : ℝ) ^ k * x = (j : ℝ) + u := by
  induction k with
  | zero => exact ⟨0, x, hx, by simp⟩
  | succ k ih =>
    obtain ⟨j, _, ⟨v, hv, rfl⟩, hprefix⟩ := ih
    refine ⟨(p : ℤ) * j + (v 0).val, Real.ofDigits (fun i => v (i + 1)),
      ⟨fun i => v (i + 1), fun i => hv (i + 1), rfl⟩, ?_⟩
    rw [pow_succ', mul_assoc, hprefix, mul_add, ofDigits_shift_one hp]
    push_cast
    ring

/-- Every point of the scaled sum satisfies the same bound at an absolute resonance. -/
theorem digitSum_fract_le {p d q e k m : ℕ} (hp : 1 < p) (hq : 1 < q)
    {scale ε z : ℝ} (hz : z ∈ digitSum p d q e scale)
    (hlo : 0 ≤ (p : ℝ) ^ k * scale - (q : ℝ) ^ m)
    (hhi : (p : ℝ) ^ k * scale - (q : ℝ) ^ m ≤ ε) :
    Int.fract ((p : ℝ) ^ k * z) ≤ hullLength p d + hullLength q e + ε * hullLength q e := by
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  obtain ⟨i, u, hu, hshiftx⟩ := digitSet_shift hp hx k
  obtain ⟨j, v, hv, hshifty⟩ := digitSet_shift hq hy m
  obtain ⟨hu₀, hu₁⟩ := digitSet_bounds hp hu
  obtain ⟨hv₀, hv₁⟩ := digitSet_bounds hq hv
  obtain ⟨hy₀, hy₁⟩ := digitSet_bounds hq hy
  let δ := (p : ℝ) ^ k * scale - (q : ℝ) ^ m
  have hδy : 0 ≤ δ * y := mul_nonneg hlo hy₀
  have hδy' : δ * y ≤ ε * hullLength q e :=
    mul_le_mul hhi hy₁ hy₀ (hlo.trans hhi)
  have hsplit : (p : ℝ) ^ k * (x + scale * y) = ((i + j : ℤ) : ℝ) + (u + v + δ * y) := calc
    _ = (p : ℝ) ^ k * x + (q : ℝ) ^ m * y + δ * y := by dsimp [δ]; ring
    _ = _ := by rw [hshiftx, hshifty]; push_cast; ring
  rw [hsplit, Int.fract_intCast_add]
  have hfloorZ : 0 ≤ ⌊u + v + δ * y⌋ := Int.floor_nonneg.mpr (by linarith)
  have hfloor : (0 : ℝ) ≤ (⌊u + v + δ * y⌋ : ℤ) := by exact_mod_cast hfloorZ
  unfold Int.fract
  linarith

/-- Nullity of the actual digit sum at every scale admitting unbounded absolute
resonances, provided the two digit tails and the displacement fit below one. -/
theorem volume_digitSum_of_resonances {p d q e : ℕ} (hp : 1 < p) (hq : 1 < q)
    {scale ε : ℝ} (hε : 0 ≤ ε)
    (hnarrow : hullLength p d + hullLength q e + ε * hullLength q e < 1)
    (hres : ∀ N : ℕ, ∃ k ≥ N, ∃ m : ℕ,
      0 ≤ (p : ℝ) ^ k * scale - (q : ℝ) ^ m ∧ (p : ℝ) ^ k * scale - (q : ℝ) ^ m ≤ ε) :
    volume (digitSum p d q e scale) = 0 := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hs : 0 ≤ hullLength p d := div_nonneg (by positivity) (sub_nonneg.mpr hpR.le)
  have ht : 0 ≤ hullLength q e := div_nonneg (by positivity) (sub_nonneg.mpr hqR.le)
  apply volume_zero_of_missing_interval _ (add_nonneg (add_nonneg hs ht) (mul_nonneg hε ht))
    hnarrow le_rfl
  intro R
  have htends := tendsto_pow_atTop_atTop_of_one_lt hpR
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htends.eventually (eventually_ge_atTop R))
  obtain ⟨k, hk, m, hlo, hhi⟩ := hres N
  exact ⟨(p : ℝ) ^ k, hN k hk, fun z hz hgap =>
    (not_lt_of_ge (digitSum_fract_le hp hq hz hlo hhi)) hgap.1⟩

/-- The base-three/base-four binary-digit sum misses (11/12, 1) at each
one-sided resonance of absolute width 1/4. -/
theorem three_four_fract_le {scale z : ℝ} {k m : ℕ} (hz : z ∈ digitSum 3 1 4 1 scale)
    (hlo : 0 ≤ (3 : ℝ) ^ k * scale - 4 ^ m) (hhi : (3 : ℝ) ^ k * scale - 4 ^ m ≤ 1 / 4) :
    Int.fract ((3 : ℝ) ^ k * z) ≤ 11 / 12 := by
  convert digitSum_fract_le (p := 3) (q := 4) (by decide) (by decide) hz hlo hhi using 1 <;>
    norm_num [hullLength]

theorem volume_three_four_of_resonances {scale : ℝ}
    (hres : ∀ N : ℕ, ∃ k ≥ N, ∃ m : ℕ,
      0 ≤ (3 : ℝ) ^ k * scale - 4 ^ m ∧ (3 : ℝ) ^ k * scale - 4 ^ m ≤ 1 / 4) :
    volume (digitSum 3 1 4 1 scale) = 0 := by
  apply volume_digitSum_of_resonances (ε := 1/4) (by decide) (by decide) (by norm_num)
  · norm_num [hullLength]
  · exact hres

/-- Constant digits attain the stated upper bound for the digit set. -/
theorem hullLength_mem_digitSet {p d : ℕ} (hp : 1 < p) (hd : d < p) :
    hullLength p d ∈ digitSet p d := by
  let u := fun _ : ℕ => (⟨d, hd⟩ : Fin p)
  refine ⟨u, fun _ => le_rfl, ?_⟩
  have h := ofDigits_shift_one hp u
  change (p : ℝ) * Real.ofDigits u = d + Real.ofDigits u at h
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  apply (eq_div_iff (by linarith : (p : ℝ) - 1 ≠ 0)).mpr
  linarith

/-- The arc estimate is sharp for the closed resonance window. Constant digits
give its endpoint when the frequency error is exactly 1/4. -/
theorem three_four_endpoint_control :
    (3 : ℝ) * (17 / 12) - 4 = 1 / 4 ∧
    (35 / 36 : ℝ) ∈ digitSum 3 1 4 1 (17 / 12) ∧
    Int.fract ((3 : ℝ) * (35 / 36)) = 11 / 12 := by
  refine ⟨by norm_num, ?_, Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, 2, by norm_num⟩⟩
  exact ⟨_, hullLength_mem_digitSet (by decide) (by decide),
    _, hullLength_mem_digitSet (by decide) (by decide), by norm_num [hullLength]⟩

/-- The finite base-four word 0.0011 has value 5/256. A relative error below
one percent at (53,42) still sends this point into the proposed missing arc. -/
theorem relative_error_counterexample :
    (5 / 256 : ℝ) = 1 / 4 ^ 3 + 1 / 4 ^ 4 ∧
    |(3 : ℝ) ^ 53 / 4 ^ 42 - 1| < 1 / 100 ∧
    1 / 4 < |(3 : ℝ) ^ 53 - 4 ^ 42| ∧
    Int.fract ((3 : ℝ) ^ 53 * (5 / 256)) = 255 / 256 ∧
    (255 / 256 : ℝ) ∈ Ioo (11 / 12) 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ⟨by norm_num, by norm_num⟩⟩
  apply Int.fract_eq_iff.mpr
  exact ⟨by norm_num, by norm_num, 378579016946875388609310, by norm_num⟩

/-- The point used in the relative-error counterexample belongs to the actual sum. -/
theorem relative_control_mem_digitSum : (5 / 256 : ℝ) ∈ digitSum 3 1 4 1 1 := by
  have hzero : (0 : ℝ) ∈ digitSet 3 1 :=
    ⟨fun _ => 0, fun _ => by simp, by simp [Real.ofDigits, Real.ofDigitsTerm]⟩
  refine ⟨0, hzero, 5 / 256, ?_, by ring⟩
  let u (i : ℕ) : Fin 4 := if i = 2 ∨ i = 3 then 1 else 0
  refine ⟨u, fun i => by dsimp [u]; split <;> decide, ?_⟩
  have htail : (fun i => u (i + 4)) = fun _ => (0 : Fin 4) := by
    funext i
    simp [u]
  rw [Real.ofDigits_eq_sum_add_ofDigits u 4, htail]
  norm_num [Real.ofDigits, Real.ofDigitsTerm, Finset.sum_range_succ, u]

/-! ## Density of the resonance windows -/

/-- Density of the logarithms of ratios, with an arbitrary lower bound on the
subtracted exponent. The coefficient of the other logarithm is positive. -/
theorem exists_log_center {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hir : Irrational (a / b))
    {l u : ℝ} (hlu : l < u) (N : ℕ) :
    ∃ k ≥ N, ∃ m : ℕ, 0 < m ∧ (m : ℝ) * b - k * a ∈ Ioo l u := by
  let : Fact (0 < b) := ⟨hb⟩
  let J : Set ℝ := Ioo (-u) (-l)
  let mid := (-u - l) / 2
  have hmid : mid ∈ J := by constructor <;> dsimp [mid] <;> linarith
  have hD : DenseRange (fun k : ℤ => k • (a : AddCircle b)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hir
  have hcluster : MapClusterPt (mid : AddCircle b) atTop (fun k : ℕ => k • (a : AddCircle b)) :=
    ((mapClusterPt_atTop_nsmul_tfae (mid : AddCircle b) (a : AddCircle b)).out 3 0).mp
      (hD (mid : AddCircle b))
  have hO : IsOpen (((↑) : ℝ → AddCircle b) '' J) := QuotientAddGroup.isOpenMap_coe J isOpen_Ioo
  have hfreq := hcluster.frequently (hO.mem_nhds ⟨mid, hmid, rfl⟩)
  have hlarge : ∀ᶠ k : ℕ in atTop, -l < (k : ℝ) * a :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const ha).eventually (eventually_gt_atTop _)
  obtain ⟨k, ⟨y, hy, heq⟩, hk, hkbig⟩ := (hfreq.and_eventually ((eventually_ge_atTop N).and hlarge)).exists
  have hmk : ((((k : ℝ) * a) : ℝ) : AddCircle b) = (y : AddCircle b) := by
    simpa only [← AddCircle.coe_nsmul, nsmul_eq_mul] using heq.symm
  obtain ⟨m, hm⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hmk
  change m • b = (k : ℝ) * a - y at hm
  rw [zsmul_eq_mul] at hm
  have hmR : (0 : ℝ) < m := (mul_pos_iff_of_pos_right hb).mp (by linarith [hy.2])
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hmR
  lift m to ℕ using hmZ.le
  push_cast at hm
  refine ⟨k, hk, m, by exact_mod_cast hmZ, ?_⟩
  constructor <;> linarith [hy.1, hy.2]

/-- Multiplicative independence of two integer bases implies irrationality
of the ratio of their logarithms. -/
theorem irrational_log_div_of_independent {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hind : ∀ n : ℕ, 0 < n → ∀ m : ℕ, 0 < m → p ^ n ≠ q ^ m) :
    Irrational (Real.log p / Real.log q) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hlp := Real.log_pos hpR
  have hlq := Real.log_pos hqR
  rintro ⟨r, hr⟩
  have hrR : (0 : ℝ) < r := hr.symm ▸ div_pos hlp hlq
  have hnum := Rat.num_pos.mpr (by exact_mod_cast hrR : (0 : ℚ) < r)
  have hn : ((r.num.toNat : ℕ) : ℝ) = r.num := by exact_mod_cast Int.toNat_of_nonneg hnum.le
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  rw [Rat.cast_def] at hr
  have hm := (div_eq_div_iff hden hlq.ne').mp hr
  have hp₀ : (0 : ℝ) < p := by linarith
  have hq₀ : (0 : ℝ) < q := by linarith
  have heq : (p : ℝ) ^ r.den = (q : ℝ) ^ r.num.toNat := by
    apply Real.log_injOn_pos (pow_pos hp₀ r.den) (pow_pos hq₀ r.num.toNat)
    rw [Real.log_pow, Real.log_pow, hn]
    linarith
  exact hind r.den r.den_pos r.num.toNat (by omega) (by exact_mod_cast heq)

private theorem three_four_independent (n : ℕ) (_ : 0 < n) (m : ℕ) (hm : 0 < m) :
    (3 : ℕ) ^ n ≠ 4 ^ m := by
  intro heq
  have hEven : Even ((4 : ℕ) ^ m) := Nat.even_pow.mpr ⟨by decide, hm.ne'⟩
  rw [← heq] at hEven
  exact (by decide : ¬ Even (3 : ℕ)) (Nat.even_pow.mp hEven).1

/-- Open one-sided resonance windows in the positive parameter space. -/
def resonanceWindow (p q : ℕ) (ε : ℝ) (N : ℕ) : Set (Ioi (0 : ℝ)) :=
  ⋃ k : ℕ, ⋃ (_ : N ≤ k), ⋃ m : ℕ, ⋃ (_ : 0 < m),
    {s | (p : ℝ) ^ k * s.val - (q : ℝ) ^ m ∈ Ioo 0 ε}

theorem isOpen_resonanceWindow (p q : ℕ) (ε : ℝ) (N : ℕ) :
    IsOpen (resonanceWindow p q ε N) := by
  apply isOpen_iUnion; intro k
  apply isOpen_iUnion; intro hk
  apply isOpen_iUnion; intro m
  apply isOpen_iUnion; intro hm
  exact isOpen_Ioo.preimage (by fun_prop)

theorem dense_resonanceWindow {p q : ℕ} (hp : 1 < p) (hq : 1 < q) {ε : ℝ} (hε : 0 < ε)
    (hir : Irrational (Real.log p / Real.log q)) (N : ℕ) :
    Dense (resonanceWindow p q ε N) := by
  apply dense_iff_exists_between.mpr
  intro l u hlu
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hp₀ : (0 : ℝ) < p := by linarith
  have hq₀ : (0 : ℝ) < q := by linarith
  obtain ⟨k, hk, m, hm, hcenter⟩ := exists_log_center (Real.log_pos hpR) (Real.log_pos hqR)
    hir (Real.log_lt_log l.property (show (l : ℝ) < u from hlu)) N
  let c := (q : ℝ) ^ m / (p : ℝ) ^ k
  have he : Real.exp ((m : ℝ) * Real.log q - k * Real.log p) = c := by
    rw [← Real.log_pow, ← Real.log_pow, Real.exp_sub, Real.exp_log (pow_pos hq₀ _),
      Real.exp_log (pow_pos hp₀ _)]
  have hlc : (l : ℝ) < c := by
    simpa only [he, Real.exp_log l.property] using Real.exp_lt_exp.mpr hcenter.1
  have hcu : c < (u : ℝ) := by
    simpa only [he, Real.exp_log u.property] using Real.exp_lt_exp.mpr hcenter.2
  have hcp : c < ((q : ℝ) ^ m + ε) / (p : ℝ) ^ k :=
    (div_lt_div_iff_of_pos_right (pow_pos hp₀ _)).mpr (lt_add_of_pos_right _ hε)
  obtain ⟨v, hcv, hv⟩ := exists_between (lt_min hcu hcp)
  refine ⟨⟨v, l.property.trans (hlc.trans hcv)⟩, ?_, hlc.trans hcv, (lt_min_iff.mp hv).1⟩
  simp only [resonanceWindow, mem_iUnion, exists_prop, mem_ofPred_eq]
  refine ⟨k, hk, m, hm, ?_⟩
  have hlo := (div_lt_iff₀ (pow_pos hp₀ k)).mp hcv
  have hhi := (lt_div_iff₀ (pow_pos hp₀ k)).mp (lt_min_iff.mp hv).2
  constructor <;> linarith

theorem denseGdelta_resonances {p q : ℕ} (hp : 1 < p) (hq : 1 < q) {ε : ℝ} (hε : 0 < ε)
    (hir : Irrational (Real.log p / Real.log q)) :
    Dense (⋂ N, resonanceWindow p q ε N) ∧ IsGδ (⋂ N, resonanceWindow p q ε N) := by
  let : BaireSpace (Ioi (0 : ℝ)) := isOpen_Ioi.baireSpace
  exact ⟨dense_iInter_of_isOpen_nat (isOpen_resonanceWindow p q ε) (dense_resonanceWindow hp hq hε hir),
    IsGδ.iInter fun N => (isOpen_resonanceWindow p q ε N).isGδ⟩


/-! ## The full zero set -/

/-- The restricted digit sequences form a closed subset of a compact product
of finite spaces. Their continuous image is the digit set. -/
theorem isCompact_digitSet (p d : ℕ) : IsCompact (digitSet p d) := by
  let A : Set (ℕ → Fin p) := ⋂ i : ℕ, (fun u => u i) ⁻¹' {v : Fin p | v.val ≤ d}
  have hA : IsClosed A := isClosed_iInter fun i =>
    (Set.toFinite {v : Fin p | v.val ≤ d}).isClosed.preimage (continuous_apply i)
  have heq : digitSet p d = Real.ofDigits '' A := by
    ext x
    simp [digitSet, A]
  rw [heq]
  exact hA.isCompact.image Real.continuous_ofDigits

/-- If the digit sum has measure less than r at one scale, compactness gives
a neighborhood of scales on which its measure stays below r. -/
theorem isOpen_measure_digitSum_lt (p d q e : ℕ) (r : ℝ≥0∞) :
    IsOpen {s : Ioi (0 : ℝ) | volume (digitSum p d q e s.val) < r} := by
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  obtain ⟨U, hsub, hUo, hUr⟩ := (digitSum p d q e s.val).exists_isOpen_lt_of_lt r hs
  let f : Ioi (0 : ℝ) × (ℝ × ℝ) → ℝ := fun z => z.2.1 + z.1.val * z.2.2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hUK : ({s} : Set _) ×ˢ (digitSet p d ×ˢ digitSet q e) ⊆ f ⁻¹' U := by
    rintro ⟨s', x, y⟩ ⟨(rfl : s' = s), hx, hy⟩
    exact hsub ⟨x, hx, y, hy, rfl⟩
  obtain ⟨V, W, hVo, _, hsV, hKW, hVW⟩ := generalized_tube_lemma isCompact_singleton
    ((isCompact_digitSet p d).prod (isCompact_digitSet q e)) (hUo.preimage hf) hUK
  refine mem_of_superset (hVo.mem_nhds (singleton_subset_iff.mp hsV)) ?_
  intro t ht
  refine lt_of_le_of_lt (measure_mono ?_) hUr
  rintro z ⟨x, hx, y, hy, rfl⟩
  exact hVW (show (t, (x, y)) ∈ V ×ˢ W from ⟨ht, hKW ⟨hx, hy⟩⟩)

/-- The entire zero set in the positive parameter space is a Gδ. -/
theorem isGδ_null_digitSum (p d q e : ℕ) :
    IsGδ {s : Ioi (0 : ℝ) | volume (digitSum p d q e s.val) = 0} := by
  let U (n : ℕ) : Set (Ioi (0 : ℝ)) := {s | volume (digitSum p d q e s.val) < (n : ℝ≥0∞)⁻¹}
  have heq : {s : Ioi (0 : ℝ) | volume (digitSum p d q e s.val) = 0} = ⋂ n, U n := by
    ext s
    simp only [mem_iInter, U, mem_ofPred_eq]
    constructor
    · intro h n
      simp [h]
    · intro h
      by_contra hn
      obtain ⟨n, hlt⟩ := ENNReal.exists_inv_nat_lt hn
      exact (h n).asymm hlt
  rw [heq]
  exact IsGδ.iInter fun n => (isOpen_measure_digitSum_lt p d q e (n : ℝ≥0∞)⁻¹).isGδ

/-- Below the digit-width threshold, the full set of positive scales giving
a null sum is a dense Gδ. Multiplicative independence supplies the resonances. -/
theorem denseGdelta_null_digitSum {p d q e : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hind : ∀ n : ℕ, 0 < n → ∀ m : ℕ, 0 < m → p ^ n ≠ q ^ m)
    (hnarrow : hullLength p d + hullLength q e < 1) :
    Dense {s : Ioi (0 : ℝ) | volume (digitSum p d q e s.val) = 0} ∧
    IsGδ {s : Ioi (0 : ℝ) | volume (digitSum p d q e s.val) = 0} := by
  refine ⟨?_, isGδ_null_digitSum p d q e⟩
  let ε := (1 - (hullLength p d + hullLength q e)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hs : 0 ≤ hullLength p d := div_nonneg (by positivity) (sub_nonneg.mpr hpR.le)
  have hfit : hullLength p d + hullLength q e + ε * hullLength q e < 1 := by
    have hprod := mul_le_of_le_one_right hε.le (by linarith : hullLength q e ≤ 1)
    dsimp [ε] at *
    linarith
  apply (denseGdelta_resonances hp hq hε (irrational_log_div_of_independent hp hq hind)).1.mono
  intro s hs
  apply volume_digitSum_of_resonances hp hq hε.le hfit
  intro N
  have hw := mem_iInter.mp hs N
  simp only [resonanceWindow, mem_iUnion, exists_prop, mem_ofPred_eq] at hw
  obtain ⟨k, hk, m, _, hlo, hhi⟩ := hw
  exact ⟨k, hk, m, hlo.le, hhi.le⟩

/-- In particular, no arithmetic or existence hypothesis remains for bases 3 and 4. -/
theorem denseGdelta_null_three_four :
    Dense {s : Ioi (0 : ℝ) | volume (digitSum 3 1 4 1 s.val) = 0} ∧
    IsGδ {s : Ioi (0 : ℝ) | volume (digitSum 3 1 4 1 s.val) = 0} := by
  exact denseGdelta_null_digitSum (by decide) (by decide) three_four_independent
    (by norm_num [hullLength])

/-! ## The normalized middle Cantor sets -/

private theorem ofDigits_double {p : ℕ} (u v : ℕ → Fin p)
    (h : ∀ i, (v i).val = 2 * (u i).val) : Real.ofDigits v = 2 * Real.ofDigits u := by
  unfold Real.ofDigits
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  simp only [Real.ofDigitsTerm, h, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Mathlib's usual middle-thirds Cantor set is twice the binary-digit ternary set. -/
theorem cantorSet_eq_twice_digitSet : cantorSet = (fun x : ℝ => 2 * x) '' digitSet 3 1 := by
  ext x
  constructor
  · intro hx
    let v := (cantorToTernary x).get
    let u (i : ℕ) : Fin 3 := ⟨(v i).val / 2, by have := (v i).isLt; omega⟩
    have h (i : ℕ) : (v i).val = 2 * (u i).val := by
      have hne : (v i).val ≠ 1 := fun heq => cantorToTernary_ne_one (Fin.ext heq)
      have hlt := (v i).isLt
      dsimp [u]
      omega
    refine ⟨Real.ofDigits u, ⟨u, fun i => ?_, rfl⟩, (ofDigits_double u v h).symm.trans
      (ofDigits_cantorToTernary hx)⟩
    have := (v i).isLt
    dsimp [u]
    omega
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    let v (i : ℕ) : Fin 3 := ⟨2 * (u i).val, by have := hu i; omega⟩
    change 2 * Real.ofDigits u ∈ cantorSet
    rw [← ofDigits_double u v (fun _ => rfl)]
    apply ofDigits_zero_two_sequence_mem_cantorSet
    intro i heq
    have h := congrArg Fin.val heq
    change 2 * (u i).val = 1 at h
    omega

/-- The middle-fourths Cantor set on [0,1], with base-four digits 0 and 3. -/
def middleFourths : Set ℝ := (fun y : ℝ => 3 * y) '' digitSet 4 1

def centralSum (s : ℝ) : Set ℝ := image2 (fun x y => x + s * y) cantorSet middleFourths

/-- Conversion between the normalized middle Cantor sets and the two digit sets. -/
theorem volume_centralSum (s : ℝ) :
    volume (centralSum s) = 2 * volume (digitSum 3 1 4 1 (3 / 2 * s)) := by
  have hpre : centralSum s = (fun z : ℝ => (1 / 2) * z) ⁻¹' digitSum 3 1 4 1 (3 / 2 * s) := by
    unfold centralSum middleFourths
    rw [cantorSet_eq_twice_digitSet]
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x, hx, y, hy, by ring⟩
    · rintro ⟨x, hx, y, hy, hz⟩
      refine ⟨2*x, ⟨x, hx, rfl⟩, 3*y, ⟨y, hy, rfl⟩, ?_⟩
      linarith
  rw [hpre, Real.volume_preimage_mul_left (by norm_num : (1/2 : ℝ) ≠ 0)]
  norm_num

/-- The full set of positive scales at which the normalized middle-thirds and
middle-fourths Cantor sets have a null sum is a dense Gδ. -/
theorem denseGdelta_null_centralSum :
    Dense {s : Ioi (0 : ℝ) | volume (centralSum s.val) = 0} ∧
    IsGδ {s : Ioi (0 : ℝ) | volume (centralSum s.val) = 0} := by
  let e : Ioi (0 : ℝ) ≃ₜ Ioi (0 : ℝ) := {
    toFun := fun s => ⟨3 / 2 * s.val, mul_pos (by norm_num : (0 : ℝ) < 3 / 2) s.property⟩
    invFun := fun s => ⟨2 / 3 * s.val, mul_pos (by norm_num : (0 : ℝ) < 2 / 3) s.property⟩
    left_inv := fun s => Subtype.ext (by dsimp; ring)
    right_inv := fun s => Subtype.ext (by dsimp; ring)
    continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _ }
  have heq : {s : Ioi (0 : ℝ) | volume (centralSum s.val) = 0} =
      e ⁻¹' {s : Ioi (0 : ℝ) | volume (digitSum 3 1 4 1 s.val) = 0} := by
    ext s
    change volume (centralSum s.val) = 0 ↔ volume (digitSum 3 1 4 1 (3 / 2 * s.val)) = 0
    simp [volume_centralSum]
  rw [heq]
  exact ⟨e.isOpenQuotientMap.dense_preimage_iff.mpr denseGdelta_null_three_four.1,
    denseGdelta_null_three_four.2.preimage e.continuous⟩

#print axioms volume_zero_of_missing_interval
#print axioms bounded_frequencies_control
#print axioms relative_error_counterexample
#print axioms volume_digitSum_of_resonances
#print axioms three_four_fract_le
#print axioms volume_three_four_of_resonances
#print axioms three_four_endpoint_control
#print axioms relative_control_mem_digitSum
#print axioms denseGdelta_resonances
#print axioms denseGdelta_null_digitSum
#print axioms denseGdelta_null_three_four
#print axioms denseGdelta_null_centralSum

end CantorSums
