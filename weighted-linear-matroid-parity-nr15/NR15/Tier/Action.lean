import NR15.Tier.ControlFee
/-! Multiplication of the entire finished dictionary by the external
block of probes. The same local accounting handles rank-zero cells. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR15.Tier.Stream SignedTerminal Trim
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Hand F} {s : Saved F} {n D : ℕ}

def tests (x : Hand F) (D : ℕ) (G : Grid F) :=
  rectangle D (2*pairs x+1) (fun i k => G i (axisAt x (k-1)))

abbrev Packet (F : Type) := (Hand F × Saved F) × ℕ × Grid F
abbrev build (x : Hand F) (s : Saved F) (D : ℕ) (G : Grid F) : Feed.Input F (Hand F × Saved F) :=
  ((rack x,D),tests x D G,every (2*pairs x),(x,s),palette s)
def action (x : Hand F) (s : Saved F) (D : ℕ) (G : Grid F) :=
  Feed.run (fun v : Hand F × Saved F => query v.1 v.2) (build x s D G)
abbrev actionTime (x : Hand F) (D : ℕ) := Panel.rate D (rack x) (2*pairs x)

theorem Compact.action_eq (h : Compact x s n) (v : n = 2*pairs x) (G : Grid F)
    {i k : ℕ} (u : i < D) (b : k < n) :
    action x s D G i k =
      ∑ j : Axis x, G i (axisAt x (number x j).val) * query x s k (spot x j) := by
  have p : k < 2*pairs x := by omega
  have e : (every (2*pairs x)).2 k = k := tab_in _ _ p
  have w := Trim.Shape.run_eq h (tests x D G) u (J:=every (2*pairs x)) p
    (show (every (2*pairs x)).2 k < n by rw [e];exact b)
  rw [e] at w
  apply w.trans
  apply Finset.sum_congr rfl
  intro j _
  have t : spot x j < 2*pairs x+1 := Nat.succ_lt_succ (number x j).isLt
  rw [tests,rectangle_in _ u t,spot,Nat.add_sub_cancel]

variable (x : I → Hand F) (s : I → Saved F) (D : I → ℕ) (G : I → Grid F)
  (b : ∀ i, (palette (s i)).1.1 ≤ rack (x i))

include b in
theorem paid_action :
    Paid F (fun i => ((x i,s i),D i,G i)) (fun i => action (x i) (s i) (D i) (G i))
      (fun i => actionTime (x i) (D i)) := by
  let A : I → Packet F := fun i => ((x i,s i),D i,G i)
  let t := fun i => build (x i) (s i) (D i) (G i)
  let T := fun i => actionTime (x i) (D i)
  have h := Feed.budget t (fun i => rack_pos (x i))
  have v (i) : (D i:ℝ) ≤ T i ∧ (↑(2*pairs (x i)+1:ℕ):ℝ) ≤ T i ∧
      (D i:ℝ) * (↑(2*pairs (x i)+1:ℕ):ℝ) ≤ T i := by
    have g := rack_pos (x i)
    exact Wire.GridOp.grid (m:=D i+rack (x i)) (t:=2*pairs (x i)+rack (x i))
      (by omega) (by omega) (by rw [Nat.cast_add,Nat.cast_add];exact Panel.area g)
      (Nat.le_add_right ..) (by omega)
  have a := Paid.input (F:=F) (a:=A) (T:=T)
  have z := Fixed.payRect Fixed.right.fst
    (show Fixed F (fun w : Packet F => 2*pairs w.1.1+1) by circuit)
    (show Fixed F (fun w : (Packet F × ℕ) × ℕ => w.1.1.2.2 w.1.2
      (axisAt w.1.1.1.1 (w.2-1))) by circuit) A h v
  have r := a.fst.fst.thenFixed fixed_twice h
  have y := Fixed.payTab (F:=F) (show Fixed F (fun w : Packet F => 2*pairs w.1.1) by circuit)
    (Fixed.num 0) Fixed.right A h (fun i => (Panel.room (a:=D i) (c:=2*pairs (x i))
      (rack_pos (x i))).2.1)
  have o : Paid F A t T :=
    ((a.fst.fst.thenFixed fixed_rack h).pair a.snd.fst).pair
      (z.pair ((r.pair y).pair (a.fst.pair a.fst.snd.snd.snd)))
  exact o.seq (Feed.paid t (fun i => rack_pos (x i)) b
    (fun v : Hand F × Saved F => query v.1 v.2) fixed_query)

end NR15.Tier.Deal
