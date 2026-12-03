import LmpJoin

/-! Compact invariant sets between two consecutive dyadic entropy levels.
    The two boundary alphabets refine at each step by concatenating real words. -/

open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace CantorTransfers.LMP
noncomputable section
open Classical

def width (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => width a n + width a n

theorem width_eq (a n : ℕ) : width a n = a*2^n := by
  induction n with
  | zero => simp [width]
  | succ n ih => simp only [width,ih,pow_succ]; ring

def countBits (e : Code 2) (n : ℕ) := wordNat n (atBlock e 0 n)

theorem count_succ (e : Code 2) (n : ℕ) :
    countBits e (n+1) = 2*countBits e n + (e n).val := by
  have he : (fun i : Fin n => atBlock e 0 (n+1) i.castSucc) = atBlock e 0 n := rfl
  change 2*wordNat n _ + _ = 2*wordNat n _ + _
  rw [he]
  simp [atBlock]

def levels {p a : ℕ} (A : Finset (Word p a)) (z : Word p a) (e : Code 2) :
    (n : ℕ) → Finset (Word p (width a n)) × Finset (Word p (width a n))
  | 0 => ({z},A)
  | n+1 =>
    let v := levels A z e n
    let L := if (e n).val = 0 then v.1 else v.2
    (joinWords L v.1,joinWords L v.2)

theorem level_subset {p a : ℕ} {A : Finset (Word p a)} {z : Word p a}
    (hz : z ∈ A) (e : Code 2) (n : ℕ) :
    (levels A z e n).1 ⊆ (levels A z e n).2 := by
  induction n with
  | zero => exact Finset.singleton_subset_iff.mpr hz
  | succ n ih => exact join_mono (by rfl) ih

theorem level_cards {p a : ℕ} (A : Finset (Word p a)) (z : Word p a)
    (e : Code 2) (n : ℕ) :
    (levels A z e n).1.card = A.card^(countBits e n) ∧
    (levels A z e n).2.card = A.card^(countBits e n+1) := by
  induction n with
  | zero =>
    change ({z} : Finset (Word p a)).card = A.card^0 ∧ A.card = A.card^(0+1)
    simp
  | succ n ih =>
    let X := (levels A z e n).1
    let Y := (levels A z e n).2
    let L := if (e n).val = 0 then X else Y
    have hl : L.card = A.card^(countBits e n+(e n).val) := by
      by_cases he : (e n).val = 0
      · simpa only [L,if_pos he,he,Nat.add_zero] using ih.1
      · have he' : (e n).val = 1 := by have := (e n).isLt; omega
        dsimp only [L]
        rw [if_neg he,he']
        exact ih.2
    change (joinWords L X).card = _ ∧ (joinWords L Y).card = _
    rw [card_join,card_join,hl,count_succ]
    change _*(levels A z e n).1.card = _ ∧ _*(levels A z e n).2.card = _
    rw [ih.1,ih.2,← pow_add,← pow_add]
    constructor <;> congr 1 <;> omega

theorem level_nonempty {p a : ℕ} {A : Finset (Word p a)} {z : Word p a}
    (hz : z ∈ A) (e : Code 2) (n : ℕ) : (levels A z e n).1.Nonempty :=
  Finset.card_pos.mp ((level_cards A z e n).1 ▸ pow_pos (Finset.card_pos.mpr ⟨z,hz⟩) _)

theorem levels_nesting {p a : ℕ} (ha : 0 < a) {A : Finset (Word p a)} {z : Word p a}
    (hz : z ∈ A) (e : Code 2) :
    Monotone (fun n => phaseCodes (levels A z e n).1) ∧
    Antitone (fun n => phaseCodes (levels A z e n).2) := by
  have step (n : ℕ) :
      phaseCodes (levels A z e n).1 ⊆ phaseCodes (levels A z e (n+1)).1 ∧
      phaseCodes (levels A z e (n+1)).2 ⊆ phaseCodes (levels A z e n).2 := by
    let X := (levels A z e n).1
    let Y := (levels A z e n).2
    let L := if (e n).val = 0 then X else Y
    have hXY : X ⊆ Y := level_subset hz e n
    have hXL : X ⊆ L := by dsimp only [L]; split <;> first | exact hXY | rfl
    have hLY : L ⊆ Y := by dsimp only [L]; split <;> first | exact hXY | rfl
    have hX : X.Nonempty := level_nonempty hz e n
    have hw : 0 < width a n := by rw [width_eq]; positivity
    change phaseCodes X ⊆ phaseCodes (joinWords L X) ∧ phaseCodes (joinWords L Y) ⊆ phaseCodes Y
    constructor
    · calc
        _ = phaseCodes (joinWords X X) := (phase_double hw hX).symm
        _ ⊆ _ := phase_mono (join_mono hXL (by rfl))
    · calc
        _ ⊆ phaseCodes (joinWords Y Y) := phase_mono (join_mono hLY (by rfl))
        _ = _ := phase_double hw (hX.mono hXY)
  exact ⟨monotone_nat_of_le_succ (fun n => (step n).1),
    antitone_nat_of_succ_le (fun n => (step n).2)⟩

def coreCodes {p a : ℕ} (A : Finset (Word p a)) (z : Word p a) (e : Code 2) :
    Set (Code p) := closure (⋃ n : ℕ, phaseCodes (levels A z e n).1)

theorem core_bounds {p a : ℕ} (ha : 0 < a) {A : Finset (Word p a)} {z : Word p a}
    (hz : z ∈ A) (e : Code 2) (n : ℕ) :
    phaseCodes (levels A z e n).1 ⊆ coreCodes A z e ∧
    coreCodes A z e ⊆ phaseCodes (levels A z e n).2 := by
  unfold coreCodes
  refine ⟨(subset_iUnion (fun k : ℕ => phaseCodes (levels A z e k).1) n).trans subset_closure,
    closure_minimal ?_ (phase_compact _).isClosed⟩
  apply iUnion_subset
  intro m
  obtain h | h := le_total m n
  · exact ((levels_nesting ha hz e).1 h).trans (phase_mono (level_subset hz e n))
  · exact (phase_mono (level_subset hz e m)).trans ((levels_nesting ha hz e).2 h)

theorem core_shift {p a : ℕ} (ha : 0 < a) {A : Finset (Word p a)} {z : Word p a}
    (hz : z ∈ A) (e : Code 2) :
    shiftCode 1 '' coreCodes A z e = coreCodes A z e := by
  have hf := continuous_shift (p:=p) 1
  have hm (n : ℕ) : shiftCode 1 '' phaseCodes (levels A z e n).1 = phaseCodes (levels A z e n).1 :=
    shift_phase (by rw [width_eq]; positivity) (level_nonempty hz e n)
  unfold coreCodes
  rw [← hf.isClosedMap.closure_image_eq_of_continuous hf,image_iUnion]
  simp_rw [hm]

def MissesTop {p a : ℕ} (A : Finset (Word p a)) := ∀ w ∈ A, ∃ i, (w i).val+1 < p

theorem join_misses_top {p a b : ℕ} {A : Finset (Word p a)} {B : Finset (Word p b)}
    (h : MissesTop B) : MissesTop (joinWords A B) := by
  intro w hw
  obtain ⟨⟨u,v⟩,hu,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨i,hi⟩ := h v (Finset.mem_product.mp hu).2
  exact ⟨i.natAdd a,by simpa using hi⟩

theorem level_top {p a : ℕ} {A : Finset (Word p a)} {z : Word p a}
    (hz : z ∈ A) (h : MissesTop A) (e : Code 2) (n : ℕ) :
    MissesTop (levels A z e n).1 ∧ MissesTop (levels A z e n).2 := by
  induction n with
  | zero => exact ⟨fun w hw => h w (Finset.singleton_subset_iff.mpr hz hw),h⟩
  | succ n ih => exact ⟨join_misses_top ih.1,join_misses_top ih.2⟩

#print axioms level_cards
#print axioms levels_nesting
#print axioms core_bounds
#print axioms core_shift
#print axioms level_top

end
end CantorTransfers.LMP
