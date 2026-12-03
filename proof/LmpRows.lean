import LmpLevels

/-! Each column of a physical block allows one unit digit, or none. The
    sampling estimate counts digits of arbitrarily phased infinite strings. -/

open Set Finset
open scoped BigOperators
namespace CantorTransfers.LMP
noncomputable section
open Classical

def cell {T m : ℕ} (j : Fin m) (r : Fin T) : Fin (T*m) :=
  ⟨j.val*T+r.val,by
    calc
      _ < j.val*T+T := Nat.add_lt_add_left r.isLt _
      _ = (j.val+1)*T := by ring
      _ ≤ m*T := Nat.mul_le_mul_right T j.isLt
      _ = T*m := Nat.mul_comm _ _⟩

def rowWord {p T m : ℕ} [NeZero p] (hp : 1 < p) (hT : 0 < T) (v : Fin T → Fin (m+1)) :
    Word p (T*m) := fun i =>
  if i.val/T = (v ⟨i.val%T,Nat.mod_lt _ hT⟩).val then ⟨1,hp⟩ else 0

theorem row_cell {p T m : ℕ} [NeZero p] (hp : 1 < p) (hT : 0 < T)
    (v : Fin T → Fin (m+1)) (j : Fin m) (r : Fin T) :
    ((rowWord hp hT v (cell j r)).val:ℕ) = if j.val = (v r).val then 1 else 0 := by
  have hd : (j.val*T+r.val)/T=j.val := by
    rw [Nat.mul_comm j.val T,Nat.mul_add_div hT,Nat.div_eq_of_lt r.isLt,Nat.add_zero]
  have hr : (j.val*T+r.val)%T=r.val := by simp [Nat.add_mod,Nat.mod_eq_of_lt r.isLt]
  have hi : (⟨(j.val*T+r.val)%T,Nat.mod_lt _ hT⟩ : Fin T) = r := Fin.ext hr
  simp only [rowWord,cell,hd,hi]
  split <;> rfl

theorem row_inj {p T m : ℕ} [NeZero p] (hp : 1 < p) (hT : 0 < T) :
    Function.Injective (@rowWord p T m _ hp hT) := by
  intro v w h
  funext r
  apply Fin.ext
  have hit (j : Fin m) : (if j.val=(v r).val then 1 else 0 : ℕ) =
      (if j.val=(w r).val then 1 else 0) := by
    simpa only [row_cell] using congrArg (fun W => (W (cell j r):Fin p).val) h
  by_cases hv : (v r).val < m
  · have hh := hit ⟨_,hv⟩
    by_contra hn
    simp [hn] at hh
  by_cases hw : (w r).val < m
  · have hh := hit ⟨_,hw⟩
    by_contra hn
    simp [Ne.symm hn] at hh
  have hv' := (v r).isLt
  have hw' := (w r).isLt
  omega

def rowAlphabet {p : ℕ} [NeZero p] (hp : 1 < p) {T : ℕ} (hT : 0 < T) (m : ℕ) :
    Finset (Word p (T*m)) := univ.image (@rowWord p T m _ hp hT)

theorem row_card {p T : ℕ} [NeZero p] (hp : 1 < p) (hT : 0 < T) (m : ℕ) :
    (rowAlphabet hp hT m).card = (m+1)^T := by
  rw [rowAlphabet,card_image_of_injective _ (row_inj hp hT)]
  simp

theorem row_zero {p T : ℕ} [NeZero p] (hp : 1 < p) (hT : 0 < T) (m : ℕ) :
    (0 : Word p (T*m)) ∈ rowAlphabet hp hT m := by
  refine mem_image.mpr ⟨fun _ => Fin.last m,mem_univ _,?_⟩
  funext i
  have hi : i.val/T < m := (Nat.div_lt_iff_lt_mul hT).mpr (by simpa only [Nat.mul_comm m T] using i.isLt)
  simp [rowWord,ne_of_lt hi]

theorem row_misses {p T m : ℕ} [NeZero p] (hp : 1 < p) (hT : 0 < T) (hm : 1 < m) :
    MissesTop (rowAlphabet hp hT m) := by
  intro w hw
  obtain ⟨v,_,rfl⟩ := mem_image.mp hw
  let r : Fin T := ⟨0,hT⟩
  by_cases hz : (v r).val = 0
  · refine ⟨cell (⟨1,hm⟩:Fin m) r,?_⟩
    rw [row_cell,hz]
    exact hp
  · refine ⟨cell (⟨0,by omega⟩:Fin m) r,?_⟩
    rw [row_cell,if_neg (Ne.symm hz)]
    exact hp

/-- At most one selected digit in each complete block of a column. The two
    incomplete end blocks cost at most two additional digits. -/
theorem count_rows {m : ℕ} (_hm : 0 < m) (f : ℕ → ℕ) (s J : ℕ) :
    ∑ j ∈ range J, (if (s+j)%m = f ((s+j)/m) then 1 else 0 : ℕ) ≤ J/m+2 := by
  let G := (range J).filter (fun j => (s+j)%m = f ((s+j)/m))
  have hcard : G.card ≤ (Finset.Icc (s/m) ((s+J)/m)).card := by
    apply card_le_card_of_injOn (fun j => (s+j)/m)
    · intro j hj
      have hJ := mem_range.mp (mem_filter.mp hj).1
      exact mem_Icc.mpr ⟨Nat.div_le_div_right (Nat.le_add_right _ _),
        Nat.div_le_div_right (Nat.add_le_add_left hJ.le _)⟩
    · intro j hj l hl eq
      have hj' := (mem_filter.mp hj).2
      have hl' := (mem_filter.mp hl).2
      change (s+j)/m = (s+l)/m at eq
      have hmod := hj'.trans ((congrArg f eq).trans hl'.symm)
      have e1 := Nat.div_add_mod' (s+j) m
      have e2 := Nat.div_add_mod' (s+l) m
      rw [eq,hmod] at e1
      omega
  have hbound := Nat.add_div_le_div_add_div_add_one s J m
  rw [Nat.card_Icc] at hcard
  have hsum : (∑ j ∈ range J, (if (s+j)%m = f ((s+j)/m) then 1 else 0 : ℕ)) = G.card := by
    simp [G]
  rw [hsum]
  apply hcard.trans
  apply Nat.sub_le_iff_le_add.mpr
  omega

theorem row_column {p T m : ℕ} [NeZero p] (hp : 1 < p) (hT : 0 < T) (hm : 0 < m)
    {u : Code p} (hu : u ∈ phaseCodes (rowAlphabet hp hT m)) (r J h : ℕ) :
    ∑ j ∈ range J, ((u (r+j*T+h)).val:ℝ) ≤ (J:ℝ)/m+2 := by
  obtain ⟨offset,v,hv,rfl⟩ := mem_iUnion.mp hu
  have hwords (k : ℕ) := mem_image.mp (hv k)
  choose w _ hword using hwords
  let z := offset.val+r+h
  let s := z/T
  let c : Fin T := ⟨z%T,Nat.mod_lt _ hT⟩
  have he (j : ℕ) : (shiftCode offset.val v (r+j*T+h)).val =
      if (s+j)%m = (w ((s+j)/m) c).val then 1 else 0 := by
    let i : Fin m := ⟨(s+j)%m,Nat.mod_lt _ hm⟩
    have ha := congrFun (hword ((s+j)/m)) (cell i c)
    have hh : (s+j)/m*(T*m)+i.val*T+c.val = offset.val+(r+j*T+h) := by
      calc
        _ = ((s+j)/m*m+(s+j)%m)*T+z%T := by dsimp [i,c]; ring
        _ = (s+j)*T+z%T := by rw [Nat.div_add_mod']
        _ = s*T+z%T+j*T := by ring
        _ = offset.val+(r+j*T+h) := by dsimp [s,z]; rw [Nat.div_add_mod']; ring
    have hx := congrArg Fin.val ha
    change (rowWord hp hT _ (cell i c)).val =
      (v ((s+j)/m*(T*m)+(i.val*T+c.val))).val at hx
    rw [← Nat.add_assoc,hh,row_cell] at hx
    exact hx.symm
  have hh := count_rows hm (fun k => (w k c).val) s J
  have hnat : (∑ j ∈ range J, (shiftCode offset.val v (r+j*T+h)).val) ≤ J/m+2 := by
    simpa only [he] using hh
  have hr : ((J/m:ℕ):ℝ) ≤ (J:ℝ)/m := Nat.cast_div_le
  exact (show (∑ j ∈ range J, ((shiftCode offset.val v (r+j*T+h)).val:ℝ)) ≤
    ((J/m:ℕ):ℝ)+2 by exact_mod_cast hnat).trans (by linarith)

#print axioms row_card
#print axioms row_zero
#print axioms row_misses
#print axioms count_rows
#print axioms row_column

end
end CantorTransfers.LMP
