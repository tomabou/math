import NR15.Tier.PassCost

/-! The two-pass selector costs a rank profile on the common
coordinates plus the linear pass over all representatives. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Trim
open NR53 NR15.Tier.Stream
variable {F : Type} [Field F] [DecidableEq F]
  {I : Type*} {T : I → ℝ}

abbrev Summary := (ℕ × ℕ) × ((Mem ℕ × Mem ℕ) × Mem ℕ × Mem ℕ) × Mem ℕ

def includeBit (v : Summary) (i : ℕ) :=
  decide (v.2.1.2.1 (v.2.1.1.1 i) = i+1) ||
    (decide (v.2.1.2.2 (v.2.1.1.2 i) = i+1) || decide (v.2.2 i < v.1.2))

def summary (n : ℕ) (X : Grid F) (a b : Mem ℕ) (w : Mem ℤ) (c : Ids) : Summary :=
  let p := Profile.indexed c.1 n (compact n X a b w c) w
  ((n,p.1),((a,b),owner X a w n,owner (reduced X a w n) b w n),p.2.2.2)

theorem select_eq (n : ℕ) (X : Grid F) (a b : Mem ℕ) (w : Mem ℤ) (c : Ids) :
    tab false n (includeBit (summary n X a b w c)) = select n X a b w c := by
  funext i
  by_cases r : i < n
  · simp only [select,join,inner,tab_in _ _ r]
    rfl
  · simp only [select,join,tab_out _ _ (not_lt.mp r)]

variable (n : I → ℕ) (X : I → Grid F) (a b : I → Mem ℕ) (w : I → Mem ℤ)
  (c : I → Ids) {ε : ℝ}

theorem paid_select (slack : 0 < ε) (pos : ∀ i, 0 < n i) (row : ∀ i, 0 < (c i).1) :
    Paid F (arg n X a b w c)
      (fun i => select (n i) (X i) (a i) (b i) (w i) (c i))
      (fun i => Profile.time ε (c i).1 (n i)) := by
  let T := fun i => Profile.time ε (c i).1 (n i)
  have r (i) := Profile.bounds slack (row i) (pos i)
  have len (i) : (n i:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (le_max_right ..)).trans (r i).2.1
  have k (i) : ((c i).1:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (le_max_left ..)).trans (r i).2.1
  have area (i) : ((c i).1:ℝ)*n i ≤ T i := by
    have g := (r i).2.2
    rw [← Nat.cast_mul,min_mul_max,Nat.cast_mul] at g
    exact g
  have h : Budget T := fun i => (Budget.of_nat pos i).trans (len i)
  let p := Paid.input (F := F) (a := arg n X a b w c) (T := T)
  have v := paid_compact n X a b w c h len (fun i => ⟨k i,len i,area i⟩)
  have y := (((p.snd.snd.snd.fst.pair p.fst.fst).pair v).pair p.fst.snd).seq
    (Profile.indexed_paid slack row pos _ _)
  have o := paid_owner n X a b w c h len
  have u := paid_second n X a b w c h len
  have s : Paid F (arg n X a b w c)
      (fun i => summary (n i) (X i) (a i) (b i) (w i) (c i)) T :=
    (p.fst.fst.pair y.fst).pair ((p.snd.fst.pair (o.pair u)).pair y.snd.snd.snd)
  exact (s.seq (Fixed.payTab Fixed.left.fst (Fixed.bit false)
    (show Fixed F (fun z : Summary × ℕ => includeBit z.1 z.2) by circuit)
    _ h len)).congr (fun i => select_eq _ _ _ _ _ _)

end NR15.Tier.Trim
