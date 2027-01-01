import WLMI.ColorHeight.DigitGrid

/-! # The digit configuration has exactly three real arrays -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open History BodyHeight WeightBits Layer
open Twin (tree vec same opt)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k q w n r N l t : ℕ} {s : WeightBits.State q}

abbrev bits (N l : ℕ) := vec (Fin l) (vec (Fin N) (same (A:=Bool)))
abbrev prices (n : ℕ) := Twin.pair (grid n) (grid n)
abbrev stage (C : Machine K) (r n : ℕ) := Twin.pair (same (A:=ℝ))
  (Twin.pair (prices n) (cfg C r n))
abbrev signed (C : Machine K) (r n : ℕ) := Twin.pair (same (A:=ℝ))
  (Twin.pair (table C r n) (Twin.pair (table C r n) (grid n)))
abbrev raw (C : Machine K) (r n N l : ℕ) :=
  Twin.pair (Twin.pair (grid n) (bits N l)) (cfg C r n)

theorem bit_leaves (b : LV.Bits N l) : RealLeaves s.den s.bound ((bits N l).repr b) :=
  .array fun _ => .array fun _ => .bit

theorem natural_leaves (h : Fin n → ℕ) : RealLeaves s.den s.bound ((natural n).repr h) :=
  .array fun _ => .nat (RealAt.zero ..)

theorem label_leaves (h : Lab r n) : RealLeaves s.den s.bound ((labels r n).repr h) := by
  apply Args.array
  intro i
  change RealLeaves _ _ ((opt (same (A:=Fin n))).repr (h i))
  cases h i
  · exact .empty
  · exact .full (.nat (RealAt.zero ..))

theorem table_leaves (D : Ledger C k q w) (A : Tab K r n) :
    RealLeaves s.den s.bound ((table C r n).repr A) :=
  .array fun i => .array fun j => D.scalar (A i j)

theorem side_leaves (D : Ledger C k q w) (A : Side K r n) :
    RealLeaves s.den s.bound ((side C r n).repr A) :=
  .prod (table_leaves (s:=s) D A.1) (label_leaves (s:=s) A.2)

theorem Cfg.leaves {v : Config K r n} (hv : Cfg s v) (D : Ledger C k q w) :
    RealLeaves s.den s.bound ((cfg C r n).repr v) :=
  .prod (.prod (.prod (side_leaves (s:=s) D v.tab.1) (side_leaves (s:=s) D v.tab.2))
    (.prod (.prod hv.left.array hv.right.array) (.prod (natural_leaves (s:=s) v.A)
      (.prod (natural_leaves (s:=s) v.B) (natural_leaves (s:=s) v.C))))) hv.dual.array

theorem Cfg.ofLeaves {v : Config K r n}
    (hx : RealLeaves s.den s.bound ((cfg C r n).repr v)) : Cfg s v := by
  have h := (Args.fst hx).snd.fst
  exact ⟨Rows.ofArray h.fst,Rows.ofArray h.snd,Rows.ofArray (Args.snd hx)⟩

theorem Active.raw_input {x : Stage K r n} (hx : Active s x) (D : Ledger C k q w)
    (b : LV.Bits N l) : RealLeaves s.den s.bound
      ((raw C r n N l).repr ((x.2.1.1,b),x.2.2)) :=
  .prod (.prod hx.amount.array (bit_leaves (s:=s) b)) (hx.current.leaves D)

end WLMI.ThreadBits.Digits
