import LmpLevels
import Mathlib.Data.Nat.ChineseRemainder

/-! A whole product of periodic head constraints controls the true fractional
    tails in one residue class, including arbitrary phases of every input. -/

open Set Finset
open scoped BigOperators
namespace CantorTransfers.LMP
noncomputable section
open Classical

def headAlphabet (p a H : ℕ) [NeZero p] : Finset (Word p a) :=
  univ.filter (fun w => ∀ i : Fin a, i.val < H → w i = 0)

theorem head_zero {p a H : ℕ} [NeZero p] : (0 : Word p a) ∈ headAlphabet p a H :=
  mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩

theorem head_card {p a H : ℕ} [NeZero p] (h : H ≤ a) :
    (headAlphabet p a H).card = p^(a-H) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  have he : headAlphabet p (H+b) H = joinWords ({0}:Finset (Word p H)) univ := by
    ext w
    rw [← Fin.append_castAdd_natAdd (f:=w),mem_join_append]
    constructor
    · intro hw
      refine ⟨mem_singleton.mpr (funext (fun i => ?_)),mem_univ _⟩
      have ht := (mem_filter.mp hw).2 (i.castAdd b) i.isLt
      change w (i.castAdd b) = (0 : Fin p)
      simpa only [Fin.append_left] using ht
    · rintro ⟨h0,_⟩
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro i hi
      let j : Fin H := ⟨i.val,hi⟩
      have hj : i = j.castAdd b := Fin.ext rfl
      rw [hj,Fin.append_left]
      exact congrFun (mem_singleton.mp h0) j
  rw [he,card_join]
  simp

theorem head_misses {p a H : ℕ} [NeZero p] (hp : 1 < p) (ha : 0 < a) (hH : 0 < H) :
    MissesTop (headAlphabet p a H) := by
  intro w hw
  let i : Fin a := ⟨0,ha⟩
  refine ⟨i,?_⟩
  rw [(mem_filter.mp hw).2 i hH]
  simpa using hp

theorem word_zero {p : ℕ} [NeZero p] (a : ℕ) : wordNat a (0 : Word p a) = 0 := by
  induction a with
  | zero => rfl
  | succ n ih =>
    change p*wordNat n (0 : Word p n)+0=0
    simp [ih]

theorem head_phase_tail {p a H : ℕ} [NeZero p] (hp : 1 < p) (hH : H ≤ a) {u : Code p}
    (hu : u ∈ phaseCodes (headAlphabet p a H)) :
    ∃ r : Fin a, ∀ t : ℕ, a ∣ (r.val+t) → tail u t ≤ ((p:ℝ)^H)⁻¹ := by
  obtain ⟨r,v,hv,rfl⟩ := mem_iUnion.mp hu
  refine ⟨r,?_⟩
  rintro t ⟨j,hj⟩
  have he : atBlock (shiftCode r.val v) t H = 0 := by
    funext i
    have h0 := (mem_filter.mp (hv j)).2 (⟨i.val,lt_of_lt_of_le i.isLt hH⟩:Fin a) i.isLt
    change v (r.val+(t+i.val)) = 0
    simpa only [← Nat.add_assoc,hj,Nat.mul_comm a j,atBlock] using h0
  have h := word_tail_identity hp (shiftCode r.val v) t H
  rw [he,word_zero,Nat.cast_zero,zero_add] at h
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm,h]
  exact Real.ofDigits_le_one _

theorem common_head_residue {p H : ℕ} [NeZero p] (hp : 1 < p) {ι : Type}
    (F : Finset ι) (a : ι → ℕ) (ha : ∀ i ∈ F, 0 < a i)
    (hH : ∀ i ∈ F, H ≤ a i) (hcop : Set.Pairwise (F:Set ι) (Function.onFun Nat.Coprime a))
    (u : ι → Code p) (hu : ∀ i ∈ F, u i ∈ phaseCodes (headAlphabet p (a i) H)) :
    ∃ r : Fin (∏ i ∈ F,a i), ∀ j : ℕ,
      ∑ i ∈ F, tail (u i) (r.val+j*(∏ i ∈ F,a i)) ≤ (F.card:ℝ)*((p:ℝ)^H)⁻¹ := by
  have hh (i : ι) (hi : i ∈ F) := head_phase_tail hp (hH i hi) (hu i hi)
  choose k hk using hh
  let s (i : ι) := if hi : i ∈ F then a i-(k i hi).val else 0
  have hne (i : ι) (hi : i ∈ F) : a i ≠ 0 := (ha i hi).ne'
  let r := Nat.chineseRemainderOfFinset s a F hne hcop
  refine ⟨⟨r.val,Nat.chineseRemainderOfFinset_lt_prod s a hne hcop⟩,?_⟩
  intro j
  calc
    _ ≤ ∑ _i ∈ F, ((p:ℝ)^H)⁻¹ := by
      apply sum_le_sum
      intro i hi
      apply hk i hi
      have hm := (r.property i hi).add_left (k i hi).val
      have he : (k i hi).val+s i = a i := by
        simp only [s,dif_pos hi]
        exact Nat.add_sub_of_le (k i hi).isLt.le
      rw [he] at hm
      have hv : a i ∣ (k i hi).val+r.val :=
        Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
      have ht : a i ∣ ∏ i ∈ F, a i := Finset.dvd_prod_of_mem _ hi
      rw [← Nat.add_assoc]
      exact dvd_add hv (dvd_mul_of_dvd_right ht j)
    _ = _ := by simp

#print axioms head_card
#print axioms head_phase_tail
#print axioms common_head_residue

end
end CantorTransfers.LMP
