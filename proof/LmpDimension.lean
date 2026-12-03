import LmpWords
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! A single dimension deficit for all real sets with an eventually protected class.
    The starting level can vary with the set, and the phase can vary with each point. -/

open Finset Set MeasureTheory MeasureTheory.Measure Filter
open scoped BigOperators ENNReal NNReal Topology
namespace CantorTransfers.LMP
noncomputable section
open Classical

theorem nearby_exponent {A ρ : ℝ} (hρ : 0 < ρ) (h : A*ρ < 1) :
    ∃ s : ℝ≥0, (s:ℝ) < 1 ∧ A*ρ^(s:ℝ) < 1 := by
  have hc : Continuous (fun s : ℝ => A*ρ^s) :=
    continuous_const.mul (Real.continuous_const_rpow hρ.ne')
  have h1 : ∀ᶠ s : ℝ in 𝓝[<] (1:ℝ), A*ρ^s < 1 :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt hc continuous_const).mem_nhds (by simpa using h))
  have h2 : ∀ᶠ s : ℝ in 𝓝[<] (1:ℝ), s ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨s,hsI,hs⟩ := (h2.and h1).exists
  exact ⟨⟨s,hsI.1.le⟩,hsI.2,hs⟩

theorem finite_cover_dimension (S : Set ℝ) (s : ℝ≥0)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (C : ∀ n, ι n → Set ℝ)
    {A ρ D : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) (hr : ρ < 1) (hD : 0 ≤ D)
    (hprod : A*ρ^(s:ℝ) ≤ 1)
    (hc : ∀ᶠ n in atTop, S ⊆ ⋃ i, C n i)
    (hd : ∀ n i, Metric.ediam (C n i) ≤ ENNReal.ofReal (ρ^n))
    (hn : ∀ n, (Fintype.card (ι n):ℝ) ≤ D*A^n) : dimH S ≤ (s:ℝ≥0∞) := by
  classical
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (ρ^n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hr)
  have hh := hausdorffMeasure_le_liminf_sum (s:ℝ) S _ ht C
    (Eventually.of_forall hd) hc
  have hsum (n : ℕ) : (∑ i, Metric.ediam (C n i)^(s:ℝ)) ≤ ENNReal.ofReal D := by
    have he : (ρ^n)^(s:ℝ) = (ρ^(s:ℝ))^n := by
      rw [← Real.rpow_natCast_mul hρ.le, mul_comm, Real.rpow_mul_natCast hρ.le]
    have hn' : (Fintype.card (ι n):ℝ) * (ρ^n)^(s:ℝ) ≤ D := by
      rw [he]
      calc
        _ ≤ (D*A^n)*(ρ^(s:ℝ))^n :=
          mul_le_mul_of_nonneg_right (hn n) (by positivity)
        _ = D*(A*ρ^(s:ℝ))^n := by rw [mul_pow]; ring
        _ ≤ D*1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (mul_nonneg hA (Real.rpow_nonneg hρ.le _)) hprod) hD
        _ = _ := mul_one _
    calc
      _ ≤ ∑ _i : ι n, (ENNReal.ofReal (ρ^n))^(s:ℝ) := sum_le_sum
        fun i _ => ENNReal.rpow_le_rpow (hd n i) s.property
      _ = ENNReal.ofReal ((Fintype.card (ι n):ℝ) * (ρ^n)^(s:ℝ)) := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
        exact congrArg (fun v : ℝ≥0∞ => (Fintype.card (ι n):ℝ≥0∞)*v)
          (ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hρ.le n) s.property)
      _ ≤ _ := ENNReal.ofReal_le_ofReal hn'
  have hl : liminf (fun n => ∑ i, Metric.ediam (C n i)^(s:ℝ)) atTop ≤
      ENNReal.ofReal D := by
    have hEvent : ∀ᶠ n : ℕ in atTop, (∑ i, Metric.ediam (C n i)^(s:ℝ)) ≤ ENNReal.ofReal D :=
      Eventually.of_forall hsum
    simpa only [liminf_const] using (liminf_le_liminf hEvent)
  exact dimH_le_of_hausdorffMeasure_ne_top (lt_of_le_of_lt (hh.trans hl) ENNReal.ofReal_lt_top).ne

def rowPrefix (p T J : ℕ) [NeZero p] (x : ℝ) : RowWord p T J :=
  fun j r => Real.digits x p (j.val*T+r.val)

theorem same_rows_distance {p T J : ℕ} [NeZero p] (hp : 1 < p) (hT : 0 < T)
    {x y : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1)
    (he : rowPrefix p T J x = rowPrefix p T J y) : |x-y| ≤ ((p:ℝ)^(J*T))⁻¹ := by
  have hf (i : ℕ) (hi : i < J*T) : Real.digits x p i = Real.digits y p i := by
    have hj : i/T < J := (Nat.div_lt_iff_lt_mul hT).mpr hi
    have hval := congrFun (congrFun he ⟨i/T,hj⟩) ⟨i%T,Nat.mod_lt _ hT⟩
    change Real.digits x p (i/T*T+i%T) = Real.digits y p (i/T*T+i%T) at hval
    rwa [Nat.div_add_mod'] at hval
  simpa [Real.ofDigits_digits hp hx,Real.ofDigits_digits hp hy] using Real.abs_ofDigits_sub_ofDigits_le hf

/-- This property uses the canonical digits of the entire real set. -/
def FrequentZeroClass (p T : ℕ) [NeZero p] (S : Set ℝ) : Prop :=
  ∀ᶠ k in atTop, ∀ z ∈ S, ∃ r : Fin T,
    3*k ≤ (univ.filter fun j : Fin (4*k) => rowPrefix p T (4*k) z j r = 0).card

theorem uniform_digit_deficit {p T : ℕ} [NeZero p] (hp : 1 < p) (hT : 0 < T) :
    ∃ s : ℝ≥0, (s:ℝ) < 1 ∧ ∀ S : Set ℝ, S ⊆ Ico 0 1 →
      FrequentZeroClass p T S → dimH S ≤ (s:ℝ≥0∞) := by
  let nq := (p^T+p^(T-1))^4
  let A : ℝ := nq/8
  let ρ : ℝ := ((p:ℝ)^(4*T))⁻¹
  have hpb : (1:ℝ) < p := by exact_mod_cast hp
  have hpr : (1:ℝ) < (p:ℝ)^(4*T) := one_lt_pow₀ hpb (by omega)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hr : ρ < 1 := inv_lt_one_of_one_lt₀ hpr
  have hprod : A*ρ < 1 := by
    have hq := strict_ratio hp hT
    have hq' : (nq:ℝ) < 8*((p:ℝ)^T)^4 := by exact_mod_cast hq
    change (nq:ℝ)/8*((p:ℝ)^(4*T))⁻¹ < 1
    rw [← div_eq_mul_inv, div_lt_one (by positivity), Nat.mul_comm 4 T, pow_mul]
    linarith
  obtain ⟨s,hs,hq⟩ := nearby_exponent hρ hprod
  refine ⟨s,hs,?_⟩
  intro S hS hz
  let W (k : ℕ) := coveredWords p T (4*k) (3*k)
  let C (k : ℕ) (w : W k) : Set ℝ := {z ∈ S | rowPrefix p T (4*k) z = w.val}
  apply finite_cover_dimension S s (fun k => ↥(W k)) C (A:=A) (ρ:=ρ) (D:=(T:ℝ))
    (by dsimp [A]; positivity) hρ hr (by positivity) hq.le
  · filter_upwards [hz] with k hk
    intro z hsz
    obtain ⟨r,hz'⟩ := hk z hsz
    have hw : rowPrefix p T (4*k) z ∈ W k := by
      exact mem_biUnion.mpr ⟨r,mem_univ _,mem_filter.mpr ⟨mem_univ _,hz'⟩⟩
    exact mem_iUnion.mpr ⟨⟨_,hw⟩,hsz,rfl⟩
  · intro k w
    apply Metric.ediam_le_iff.mpr
    intro x hx y hy
    obtain ⟨hxs,hxw⟩ := hx
    obtain ⟨hys,hyw⟩ := hy
    have he := same_rows_distance hp hT (hS hxs) (hS hys) (hxw.trans hyw.symm)
    rw [edist_dist,Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    convert he using 1
    dsimp [ρ]
    rw [inv_pow, ← pow_mul]
    congr 2
    ring
  · intro k
    rw [Fintype.card_coe]
    have hq' : ((W k).card:ℝ)*8^k ≤ (T:ℝ)*(nq:ℝ)^k := by
      exact_mod_cast quarter_count p T k
    change ((W k).card:ℝ) ≤ (T:ℝ)*((nq:ℝ)/8)^k
    rwa [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]

#print axioms finite_cover_dimension
#print axioms same_rows_distance
#print axioms uniform_digit_deficit

end
end CantorTransfers.LMP
