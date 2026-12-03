import LmpHead
import LmpRows
import LmpParameters

/-! Choose every infinite input system, along with one common protected
    residue period and a tail budget for each finite collection. -/

open Set Filter Finset
open scoped BigOperators ENNReal Topology
namespace CantorTransfers.LMP
noncomputable section
open Classical

theorem head_capacity {p a H : ℕ} [NeZero p] (hp : 1 < p) (h : H < a) :
    capacity p a (headAlphabet p a H).card = ((a-H:ℕ):ℝ)/(a:ℝ) := by
  rw [head_card h.le,capacity,Nat.cast_pow,Real.log_pow]
  have hl := Real.log_pos (show (1:ℝ)<p by exact_mod_cast hp)
  have ha : (0:ℝ)<a := by exact_mod_cast (by omega : 0<a)
  field_simp

theorem row_capacity {p T m : ℕ} [NeZero p] (hp : 1 < p) (hT : 0 < T) (hm : 0 < m) :
    capacity p (T*m) (rowAlphabet hp hT m).card =
      Real.log (m+1:ℕ)/((m:ℝ)*Real.log p) := by
  rw [row_card,capacity,Nat.cast_pow,Real.log_pow,Nat.cast_mul]
  have htr : (0:ℝ)<T := by exact_mod_cast hT
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  have hl := Real.log_pos (show (1:ℝ)<p by exact_mod_cast hp)
  field_simp

theorem exists_head_width {p : ℕ} (hp : 1 < p) (N : ℕ) :
    ∃ H : ℕ, 0 < H ∧ (N:ℝ)*((p:ℝ)^H)⁻¹ ≤ 1/(32*p) := by
  have hr : (1:ℝ)<p := by exact_mod_cast hp
  have hh : Tendsto (fun H : ℕ => (N:ℝ)*((p:ℝ)^H)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow,mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (p:ℝ)⁻¹)
        (inv_lt_one_of_one_lt₀ hr)).const_mul (N:ℝ)
  obtain ⟨H,hH⟩ := eventually_atTop.mp ((tendsto_order.mp hh).2 _ (by positivity : (0:ℝ)<1/(32*p)))
  exact ⟨H+1,by omega,(hH _ (by omega)).le⟩

def admissibleInputs {p : ℕ} (X : ℕ → Set (Code p)) : Set (ℕ → Code p) :=
  {u | ∀ i, u i ∈ X i}

theorem exists_digit_family {p : ℕ} [NeZero p] (hp : 1 < p) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioo 0 1) (hs : Summable (fun i => dimensionWeight (d i))) :
    ∃ (N T : ℕ) (X : ℕ → Set (Code p)) (m : ℕ → ℕ) (A : ℝ), 0 < T ∧
      (∀ i, IsCompact (X i) ∧ shiftCode 1 '' X i = X i ∧ (0:Code p) ∈ X i ∧
        dimH (Real.ofDigits '' X i) = ENNReal.ofReal (d i)) ∧
      (A ≤ 1/(32*p)) ∧ (∀ j, 0 < m j) ∧
      (∀ F : Finset ℕ, ∑ i ∈ F, (1:ℝ)/m i ≤ ((p:ℝ)-1)/(32*p)) ∧
      (∀ u ∈ admissibleInputs X, ∃ r : Fin T, ∀ j : ℕ,
        ∑ i ∈ range N, tail (u i) (r.val+j*T) ≤ A) ∧
      (∀ u ∈ admissibleInputs X, ∀ i r J h : ℕ,
        ∑ j ∈ range J, (((u (i+N)) (r+j*T+h)).val:ℝ) ≤ (J:ℝ)/m i+2) := by
  obtain ⟨N,m,hrow,hsum⟩ := exists_sparse_periods hp d hd hs
  obtain ⟨H,hH,hhead⟩ := exists_head_width hp N
  obtain ⟨a,hcop,ha⟩ := exists_head_periods H d hd
  let T := ∏ i ∈ range N, a i
  have hT : 0 < T := prod_pos (fun i _ => hH.trans (ha i).1)
  have hE (i : ℕ) := exists_invariant_dimension hp (hH.trans (ha i).1)
    (show 1 < (headAlphabet p (a i) H).card by
      rw [head_card (ha i).1.le]; exact one_lt_pow₀ hp (Nat.sub_ne_zero_of_lt (ha i).1))
    (head_misses hp (hH.trans (ha i).1) hH) head_zero (hd i).1
    (show d i ≤ capacity p (a i) (headAlphabet p (a i) H).card by
      rw [head_capacity hp (ha i).1]; exact (ha i).2)
  have hR (i : ℕ) := exists_invariant_dimension hp (Nat.mul_pos hT (by have := (hrow i).1; omega))
    (show 1 < (rowAlphabet hp hT (m i)).card by rw [row_card]; exact one_lt_pow₀ (by have := (hrow i).1; omega) hT.ne')
    (row_misses hp hT (hrow i).1) (row_zero hp hT _) (hd (i+N)).1
    (show d (i+N) ≤ capacity p (T*m i) (rowAlphabet hp hT (m i)).card by
      rw [row_capacity hp hT (by have := (hrow i).1; omega)]; exact (hrow i).2)
  choose E hEc hEs hEz hEp hEd using hE
  choose R hRc hRs hRz hRp hRd using hR
  let X (i : ℕ) := if i < N then E i else R (i-N)
  have hX (i : ℕ) : X (i+N) = R i := by simp [X]
  refine ⟨N,T,X,m,_,hT,?_,hhead,(fun i => by have := (hrow i).1; omega),hsum,?_,?_⟩
  · intro i
    by_cases h : i<N
    · simpa only [X,if_pos h] using And.intro (hEc i) ⟨hEs i,hEz i,hEd i⟩
    · have hi : i-N+N=i := by omega
      rw [show X i = R (i-N) by simp [X,h]]
      exact ⟨hRc _,hRs _,hRz _,by simpa only [hi] using hRd (i-N)⟩
  · intro u hu
    have hphi (i : ℕ) (hi : i ∈ range N) : u i ∈ phaseCodes (headAlphabet p (a i) H) := by
      apply hEp i
      simpa only [X,if_pos (mem_range.mp hi)] using hu i
    simpa only [card_range] using common_head_residue hp (range N) a
      (fun i _ => hH.trans (ha i).1) (fun i _ => (ha i).1.le)
      (fun _ _ _ _ hij => hcop hij) u hphi
  · intro u hu i r J h
    apply row_column hp hT (by have := (hrow i).1; omega) _ r J h
    apply hRp i
    simpa only [hX i] using hu (i+N)

/-- One uniform budget controls arbitrarily many finite additions. Only the
    number of incomplete blocks at the two ends depends on the number of inputs. -/
theorem residue_budget {p : ℕ} (hp : 1 < p) (m : ℕ → ℕ) (A : ℝ) (hA : A ≤ 1/(32*p))
    (h : ∀ F : Finset ℕ, ∑ i ∈ F, (1:ℝ)/m i ≤ ((p:ℝ)-1)/(32*p)) (F : Finset ℕ) :
    ∀ᶠ k : ℕ in atTop,
      (p:ℝ)*(((4*k:ℕ):ℝ)*A+∑ i ∈ F, (((4*k:ℕ):ℝ)/m i+2)/((p:ℝ)-1)) ≤ k := by
  have hpR : (1:ℝ)<p := by exact_mod_cast hp
  have hpr := hpR.trans' zero_lt_one
  have hpm := sub_pos.mpr hpR
  have htail := h F
  filter_upwards [eventually_ge_atTop (⌈4*(p:ℝ)*F.card/((p:ℝ)-1)⌉₊)] with k hk
  have hk' := (Nat.le_ceil (4*(p:ℝ)*F.card/((p:ℝ)-1))).trans (show
    (⌈4*(p:ℝ)*F.card/((p:ℝ)-1)⌉₊:ℝ) ≤ k by exact_mod_cast hk)
  have he : (∑ i ∈ F, (((4*k:ℕ):ℝ)/m i+2)/((p:ℝ)-1)) =
      (4*(k:ℝ)*(∑ i ∈ F,(1:ℝ)/m i)+2*F.card)/((p:ℝ)-1) := by
    rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.mul_sum]
    simp [div_eq_mul_inv,mul_comm]
  rw [he,Nat.cast_mul,Nat.cast_ofNat]
  have h1 := (le_div_iff₀ (by positivity : (0:ℝ)<32*p)).mp hA
  have h2 := (le_div_iff₀ (by positivity : (0:ℝ)<32*p)).mp htail
  have h3 := (div_le_iff₀ hpm).mp hk'
  rw [mul_add,mul_div_assoc']
  suffices hh : (p:ℝ)*(4*k*(∑ i ∈ F,(1:ℝ)/m i)+2*F.card)/((p:ℝ)-1) ≤
      k-(p:ℝ)*(4*k*A) by linarith
  apply (div_le_iff₀ hpm).mpr
  nlinarith [mul_nonneg (show 0 ≤ (k:ℝ) by positivity)
      (sub_nonneg.mpr h2), mul_nonneg (mul_nonneg (show (0:ℝ)≤k by positivity) hpm.le)
      (sub_nonneg.mpr h1),mul_nonneg (show (0:ℝ)≤k by positivity) hpm.le]

#print axioms exists_digit_family
#print axioms residue_budget

end
end CantorTransfers.LMP
