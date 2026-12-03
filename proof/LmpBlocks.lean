import Digits

/-! Encode a physical block of digits as one digit of a higher base.
    The coding identity holds for the real values of arbitrary infinite tails. -/

namespace CantorTransfers.LMP
noncomputable section

def wordNat {p : ℕ} : (a : ℕ) → (Fin a → Fin p) → ℕ
  | 0, _ => 0
  | n+1, w => p*wordNat n (fun i => w i.castSucc) + (w (Fin.last n)).val

theorem word_lt {p : ℕ} (a : ℕ) (w : Fin a → Fin p) : wordNat a w < p^a := by
  induction a with
  | zero => simp [wordNat]
  | succ n ih =>
    calc
      _ < p*wordNat n (fun i => w i.castSucc) + p := Nat.add_lt_add_left (w _).isLt _
      _ = p*(wordNat n (fun i => w i.castSucc)+1) := by ring
      _ ≤ p*(p^n) := Nat.mul_le_mul_left p (ih _)
      _ = p^(n+1) := (pow_succ' _ _).symm

theorem word_injective {p : ℕ} (hp : 0 < p) (a : ℕ) : Function.Injective (@wordNat p a) := by
  induction a with
  | zero =>
    intro u v _
    exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    intro u v he
    change p*wordNat n (fun i => u i.castSucc)+(u (Fin.last n)).val =
        p*wordNat n (fun i => v i.castSucc)+(v (Fin.last n)).val at he
    have hlast : u (Fin.last n) = v (Fin.last n) := by
      apply Fin.ext
      have hh := congrArg (fun z : ℕ => z%p) he
      simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt (u _).isLt,Nat.mod_eq_of_lt (v _).isLt] using hh
    rw [hlast] at he
    have hpre := ih (Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel he))
    exact funext (Fin.lastCases hlast fun i => congrFun hpre i)

def wordDigit {p a : ℕ} (w : Fin a → Fin p) : Fin (p^a) := ⟨wordNat a w,word_lt a w⟩

def atBlock {p : ℕ} (u : ℕ → Fin p) (t a : ℕ) (i : Fin a) : Fin p := u (t+i.val)

theorem word_tail_identity {p : ℕ} (hp : 1 < p) (u : ℕ → Fin p) (t a : ℕ) :
    (p:ℝ)^a * tail u t = (wordNat a (atBlock u t a):ℝ)+tail u (t+a) := by
  induction a with
  | zero => simp [wordNat]
  | succ n ih =>
    have he : (fun i : Fin n => atBlock u t (n+1) i.castSucc) = atBlock u t n := rfl
    rw [wordNat,he,Nat.cast_add,Nat.cast_mul,pow_succ',mul_assoc,ih,mul_add,digit_step hp u]
    simp only [atBlock,Fin.val_last,Nat.add_assoc]
    ring

def pack {p : ℕ} (a : ℕ) (u : ℕ → Fin p) (j : ℕ) : Fin (p^a) :=
  wordDigit (atBlock u (j*a) a)

theorem ofDigits_pack {p a : ℕ} (hp : 1 < p) (ha : 0 < a) (u : ℕ → Fin p) :
    Real.ofDigits (pack a u) = Real.ofDigits u := by
  let Q := p^a
  have hQ : 1 < Q := one_lt_pow₀ hp ha.ne'
  have hQR : (1:ℝ) < Q := by exact_mod_cast hQ
  let f (j : ℕ) := tail (pack a u) j - tail u (j*a)
  have step (j : ℕ) : (Q:ℝ)*f j = f (j+1) := by
    unfold f
    rw [mul_sub,digit_step hQ]
    dsimp only [Q]
    rw [Nat.cast_pow]
    rw [word_tail_identity hp u]
    simp [pack,wordDigit,Nat.add_mul]
  have hn (j : ℕ) : (Q:ℝ)^j*f 0 = f j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',mul_assoc,ih,step]
  have bound (j : ℕ) : |f j| ≤ 1 := by
    dsimp only [f,tail]
    simpa only [sub_zero] using abs_sub_le_of_le_of_le (Real.ofDigits_nonneg _)
      (Real.ofDigits_le_one _) (Real.ofDigits_nonneg _) (Real.ofDigits_le_one _)
  have hf : f 0 = 0 := by
    by_contra he
    have hpos := abs_pos.mpr he
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/|f 0|) hQR
    rw [div_lt_iff₀ hpos] at hj
    have hh := bound j
    rw [← hn j,abs_mul,abs_of_pos (pow_pos (by linarith : (0:ℝ)<Q) j)] at hh
    linarith
  simpa [f,tail] using sub_eq_zero.mp hf

def flatten {p a : ℕ} (ha : 0 < a) (w : ℕ → Fin a → Fin p) (n : ℕ) : Fin p :=
  w (n/a) ⟨n%a,Nat.mod_lt n ha⟩

theorem atBlock_flatten {p a : ℕ} (ha : 0 < a) (w : ℕ → Fin a → Fin p) (j : ℕ) :
    atBlock (flatten ha w) (j*a) a = w j := by
  funext i
  simp [atBlock,flatten,Nat.mul_comm j a,Nat.mul_add_div ha,
    Nat.div_eq_of_lt i.isLt,Nat.mod_eq_of_lt i.isLt]

theorem flatten_blocks {p a : ℕ} (ha : 0 < a) (u : ℕ → Fin p) :
    flatten ha (fun j => atBlock u (j*a) a) = u := by
  funext i
  change u (i/a*a+i%a) = u i
  rw [Nat.div_add_mod']

#print axioms word_injective
#print axioms word_tail_identity
#print axioms ofDigits_pack
#print axioms atBlock_flatten
#print axioms flatten_blocks

end
end CantorTransfers.LMP
