import LmpLevels

/-! Realize any prescribed dimension under the capacity of a finite block alphabet. -/

open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace CantorTransfers.LMP
noncomputable section
open Classical

def capacity (p a b : ℕ) : ℝ := Real.log b / ((a:ℝ)*Real.log p)

theorem phase_dimension {p a : ℕ} (hp : 1 < p) (ha : 0 < a) {A : Finset (Word p a)}
    (hb : 1 < A.card) (htop : MissesTop A) :
    dimH (Real.ofDigits '' phaseCodes A) = ENNReal.ofReal (capacity p a A.card) := by
  have hpr : (1:ℝ) < p := by exact_mod_cast hp
  have hbr : (1:ℝ) < A.card := by exact_mod_cast hb
  have hqr : 0 < ((p^a : ℕ):ℝ) := by positivity
  have hd : 0 < (a:ℝ)*Real.log p := mul_pos (by exact_mod_cast ha) (Real.log_pos hpr)
  have hg : 0 < capacity p a A.card := div_pos (Real.log_pos hbr) hd
  let s : ℝ≥0 := ⟨capacity p a A.card,hg.le⟩
  have he : (((p^a:ℕ):ℝ))^(s:ℝ) = A.card := by
    rw [Real.rpow_def_of_pos hqr,Nat.cast_pow,Real.log_pow]
    change Real.exp (((a:ℝ)*Real.log p)*(Real.log A.card/((a:ℝ)*Real.log p))) = _
    rw [mul_div_cancel₀ _ hd.ne',Real.exp_log (by linarith : 0 < (A.card:ℝ))]
  rw [phase_image_dimension hp ha A,direct_image hp ha A]
  have hmax (i : Fin A.card) : ((encodeAlphabet (by omega : 0 < p) A) i).val ≤ p^a-2 := by
    let w := A.equivFin.symm i
    have hh := wordNat_missing hp w.val (htop w.val w.property)
    change wordNat a w.val ≤ p^a-2
    omega
  exact (alphabet_dimension hb (one_lt_pow₀ hp ha.ne') _ hmax
    (show 0 < s from hg) he).trans (ENNReal.ofReal_coe_nnreal (p:=s)).symm

theorem bit_frequency (e : Code 2) :
    Tendsto (fun n : ℕ => (countBits e n:ℝ)/(2:ℝ)^n) atTop (𝓝 (Real.ofDigits e)) := by
  have hgeom : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1)
  have ht : Tendsto (fun n : ℕ => tail e n/(2:ℝ)^n) atTop (𝓝 0) := by
    apply squeeze_zero _ _ hgeom
    · exact fun n => div_nonneg (Real.ofDigits_nonneg _) (by positivity)
    · intro n
      rw [← one_div]
      exact div_le_div_of_nonneg_right (Real.ofDigits_le_one _) (by positivity)
  have hident (n : ℕ) : (countBits e n:ℝ)/(2:ℝ)^n = Real.ofDigits e-tail e n/(2:ℝ)^n := by
    have he := word_tail_identity (by decide : 1<2) e 0 n
    change (↑(2:ℕ):ℝ)^n*tail e 0 = (countBits e n:ℝ)+tail e (0+n) at he
    have h0 : tail e 0 = Real.ofDigits e := by simp [tail]
    simp only [h0,Nat.zero_add,Nat.cast_ofNat] at he
    field_simp
    linarith
  simp_rw [hident]
  simpa only [sub_zero] using (tendsto_const_nhds (x:=Real.ofDigits e)).sub ht

theorem capacity_level (p a b n c : ℕ) :
    capacity p (width a n) (b^c) = ((c:ℝ)/(2:ℝ)^n)*capacity p a b := by
  simp only [capacity,width_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  ring

theorem core_dimension {p a : ℕ} (hp : 1 < p) (ha : 0 < a)
    {A : Finset (Word p a)} (hb : 1 < A.card) (hmiss : MissesTop A) {z : Word p a} (hz : z ∈ A)
    (e : Code 2) (hθ : 0 < Real.ofDigits e) :
    dimH (Real.ofDigits '' coreCodes A z e) =
      ENNReal.ofReal (Real.ofDigits e * capacity p a A.card) := by
  let c := countBits e
  have he := bit_frequency e
  have hgeom : Tendsto (fun n : ℕ => (1:ℝ)/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [one_div,inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1)
  have ht : Tendsto (fun n : ℕ => ((c n+1:ℕ):ℝ)/(2:ℝ)^n) atTop (𝓝 (Real.ofDigits e)) := by
    simpa [c,add_div] using he.add hgeom
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < c n := by
    filter_upwards [(tendsto_order.mp he).1 _ hθ] with n hn
    exact_mod_cast (div_pos_iff_of_pos_right (by positivity : 0 < (2:ℝ)^n)).mp hn
  have step (n : ℕ) (hc : 0 < c n) :
      ENNReal.ofReal (((c n:ℝ)/(2:ℝ)^n)*capacity p a A.card) ≤
        dimH (Real.ofDigits '' coreCodes A z e) ∧
      dimH (Real.ofDigits '' coreCodes A z e) ≤
        ENNReal.ofReal ((((c n+1:ℕ):ℝ)/(2:ℝ)^n)*capacity p a A.card) := by
    obtain ⟨hl,hu⟩ := core_bounds ha hz e n
    obtain ⟨hL,hU⟩ := level_top hz hmiss e n
    have hw : 0 < width a n := by rw [width_eq]; positivity
    obtain ⟨hLc,hUc⟩ := level_cards A z e n
    have hL' := phase_dimension hp hw (hLc ▸ one_lt_pow₀ hb hc.ne') hL
    have hU' := phase_dimension hp hw (hUc ▸ one_lt_pow₀ hb (Nat.succ_ne_zero _)) hU
    have h1 := dimH_mono (image_mono (f:=Real.ofDigits) hl)
    have h2 := dimH_mono (image_mono (f:=Real.ofDigits) hu)
    rw [hL',hLc,capacity_level] at h1
    rw [hU',hUc,capacity_level] at h2
    exact ⟨h1,h2⟩
  have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (he.mul_const (capacity p a A.card))
  have h2 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.mul_const (capacity p a A.card))
  apply le_antisymm
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds h2 (hpos.mono (fun n h => (step n h).2))
  · exact le_of_tendsto_of_tendsto h1 tendsto_const_nhds (hpos.mono (fun n h => (step n h).1))

/-- Every positive dimension below the block capacity occurs inside these same
    digit constraints, with compactness, the zero sequence, and exact shift invariance. -/
theorem exists_invariant_dimension {p a : ℕ} [NeZero p] (hp : 1 < p) (ha : 0 < a)
    {A : Finset (Word p a)} (hb : 1 < A.card) (hmiss : MissesTop A) (hz : (0 : Word p a) ∈ A)
    {d : ℝ} (hd : 0 < d) (hle : d ≤ capacity p a A.card) :
    ∃ X : Set (Code p), IsCompact X ∧ shiftCode 1 '' X = X ∧ (0 : Code p) ∈ X ∧
      X ⊆ phaseCodes A ∧ dimH (Real.ofDigits '' X) = ENNReal.ofReal d := by
  have hc := lt_of_lt_of_le hd hle
  obtain ⟨e,_,he⟩ := Real.ofDigits_SurjOn (b:=2) (by decide)
    (show d/capacity p a A.card ∈ Icc 0 1 from
      ⟨(div_pos hd hc).le,(div_le_one hc).mpr hle⟩)
  obtain ⟨hL,hU⟩ := core_bounds ha hz e 0
  refine ⟨coreCodes A 0 e,isClosed_closure.isCompact,core_shift ha hz e,?_,hU,?_⟩
  · apply hL
    refine mem_iUnion.mpr ⟨⟨0,ha⟩,0,?_,shift_zero _⟩
    intro j
    change atBlock (0 : Code p) (j*a) a ∈ ({0} : Finset (Word p a))
    exact Finset.mem_singleton.mpr rfl
  · rw [core_dimension hp ha hb hmiss hz e (he ▸ div_pos hd hc),he,div_mul_cancel₀ _ hc.ne']

#print axioms phase_dimension
#print axioms bit_frequency
#print axioms core_dimension
#print axioms exists_invariant_dimension

end
end CantorTransfers.LMP
