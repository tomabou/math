import NR53.TightSheet
import NR53.PrintEvaluate
import NR53.TightOutput
import NR53.RollEmitCost
import NR53.TerminalTrial
import NR53.RestoreCarry
import NR53.PrintMemo
import NR53.LevelRounds

/-! Read the compressed certificate of the actual final state and return it to the next digit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Tight

/-! Cell costs include address translation. Two guarded searches are included in each scalar entry of the output matrix. -/
section
open Matrix Finset Skew Phys Phase
open Phys.Roll hiding Addr cell cell_cost Format Position area height width line priceOut out_bound line_bound height_cost width_cost
open Phys.Bands.Level.Print hiding File arm
variable {F : Type} [Field F] {n : ℕ}
variable [DecidableEq F] {X : Type}
  {x : X → Layer F} {f : X → Bands.Level.Print.File F} {y : X → Page F}
  {i j e : X → ℕ} {u v : X → Roll.Addr} {b : X → Bool}
variable {m : X → Mem ℕ × Mem ℕ} {p r : X → ℕ} {d : X → F}

theorem row_cost (h : Fixed F r) (t : Fixed F m) (w : Fixed F f) (l : Fixed F i) :
    Fixed F (fun k => atRow (r k) (m k) (f k) (i k)) :=
  Fixed.by_test (l.lt h) (ordinary_cost (t.snd.get l))
    (Fixed.by_test (l.lt (h.inc w.fst)) (cost_arm w (l.dec h) (.bit false))
      (cost_arm w (l.dec (h.inc w.fst)) (.bit true)))

theorem col_cost (h : Fixed F p) (t : Fixed F m) (w : Fixed F f) (l : Fixed F j) :
    Fixed F (fun k => atCol (p k) (m k) (f k) (j k)) := by
  have e := l.quot (.num 2)
  exact Fixed.by_test (e.lt h) (ordinary_cost (t.snd.get (axis_cost t.fst l)))
    (cost_arm w (e.dec h) (.bit true))

theorem cell_cost {m : X → Mem ℕ} (a : Fixed F r) (h : Fixed F p) (t : Fixed F m) (w : Fixed F f)
    (l : Fixed F i) (z : Fixed F j) (c : Fixed F d) :
    Fixed F (fun k => cell (r k) (p k) (m k) (f k) (i k) (j k) (d k)) := by
  have e := z.quot (.num 2)
  have v := Fixed.by_test (l.lt (a.inc w.fst)) c (.lit 0)
  have u := axis_cost t z
  exact Fixed.by_test (e.lt h) (Fixed.by_test (u.lt a) (unit_cost l u) v)
    (Fixed.by_test ((z.rem (.num 2)).eq (.num 1))
      (unit_cost l ((a.inc w.fst).inc (e.dec h))) v)

abbrev Position (F : Type) := (Format F × ℕ) × ℕ

theorem emit_cost :
    Paid F (@id (Position F)) (fun k => emit k.1.1.1.1 k.1.1.1.2 k.1.1.2.1 k.1.1.2.2 k.1.2 k.2)
      (fun k => (search k.1.1.2.2.2.1)) := by
  have b : Budget (fun k : Position F => (search k.1.1.2.2.2.1)) :=
    fun _ => search_pos _
  have g := Fixed.var (F := F) (X := Position F)
  have u := g.fst.fst
  have a := row_cost u.fst.fst u.snd.fst u.snd.snd g.fst.snd
  have c := col_cost u.fst.snd u.snd.fst u.snd.snd g.snd
  have v := paid_value u.snd.snd a c id
  have y := Fixed.var (F := F) (X := Position F × F)
  have w := y.fst.fst.fst
  exact (Paid.input.pair v).thenFixed
    (cell_cost w.fst.fst w.fst.snd w.snd.fst.fst w.snd.snd y.fst.fst.snd y.fst.snd y.snd) b

/-! Charge allocation and evaluation of all output rows, including the old basis that becomes a block of unit columns. -/
def height (x : Format F) := x.1.1+x.2.2.1+x.2.2.1
def width (x : Format F) := 2*(x.1.2+x.2.2.1)
noncomputable def line (x : Format F) : ℝ :=
  ((width x:ℝ)+1) * (search x.2.2.2.1)
noncomputable def priceOut (x : Format F) : ℝ := ((height x:ℝ)+1)*line x

theorem line_bound : Budget (line (F := F)) :=
  Budget.mul (fun _ => by simp) (fun _ => search_pos _)

theorem out_bound : Budget (priceOut (F := F)) :=
  Budget.mul (fun _ => by simp) line_bound

theorem height_cost : Fixed F (height (F := F)) := by
  have g := Fixed.var (X := Format F) (F := F)
  exact (g.fst.fst.inc g.snd.snd.fst).inc g.snd.snd.fst

theorem width_cost : Fixed F (width (F := F)) := by
  have g := Fixed.var (X := Format F) (F := F)
  exact (Fixed.num 2).times (g.fst.snd.inc g.snd.snd.fst)

theorem table_cost : Paid F (@id (Format F))
    (fun x => tableOut x.1.1 x.1.2 x.2.1 x.2.2) priceOut := by
  let a := fun k : Tick (height (F := F)) => (k.1,k.2.val)
  let d := fun k : Tick (height (F := F)) => width k.1
  have r := line_bound.pull (fun k : Tick (height (F := F)) => k.1)
  have b : Budget (fun k : Tick (height (F := F)) => (search k.1.2.2.2.1)) :=
    fun _ => search_pos _
  have w := ((Fixed.var (F := F) (X := Format F × ℕ)).fst.seq width_cost).paid a r
  refine Paid.tabulate (n := height) (f := fun x i => tab 0 (width x)
    (emit x.1.1 x.1.2 x.2.1 x.2.2 i)) out_bound line_bound 1 ?_
    (height_cost.paid id out_bound) ((Fixed.lit 0).empty.paid id out_bound) ?_
  · intro i
    rw [Nat.cast_one,one_mul,priceOut]
    exact mul_le_mul_of_nonneg_right (by simp) (line_bound.nonneg _)
  apply Paid.tabulate (n := d) (f := fun k => emit k.1.1.1 k.1.1.2 k.1.2.1 k.1.2.2 k.2.val)
    r b 1 _ w ((Fixed.lit 0).paid a r)
  · exact emit_cost.pull (fun k : Tick d => (a k.1,k.2.val))
  intro k
  simp only [Nat.cast_one,one_mul,line,d]
  exact mul_le_mul_of_nonneg_right (by simp) (zero_le_one.trans (search_pos _))

/-! Each cut indicator is computed from the newly translated row address. -/
theorem area (x : Format F) :
    (x.2.2.1:ℝ) ≤ priceOut x ∧ (height x:ℝ) ≤ priceOut x ∧
    (x.2.2.1:ℝ)*height x ≤ priceOut x := by
  have l : (x.2.2.1:ℝ)+1 ≤ line x := by
    have a : x.2.2.1 ≤ width x := by unfold width; omega
    have b := search_pos x.2.2.2.1
    exact le_trans (add_le_add_left (Nat.cast_le.mpr a) _)
      (le_mul_of_one_le_right (by positivity) b)
  have u := mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ (height x:ℝ)+1 by positivity)
  unfold priceOut
  refine ⟨le_trans ?_ u,le_trans ?_ u,le_trans ?_ u⟩
  all_goals nlinarith [Nat.cast_nonneg (α := ℝ) (height x),Nat.cast_nonneg (α := ℝ) x.2.2.1]

def strip (x : Format F) : ℝ := ((height x:ℝ)+1)*search x.2.2.2.1

theorem strip_ge : Budget (strip (F:=F)) :=
  Budget.mul (fun _ => by simp) (fun _ => search_pos _)

theorem indicator_cost : Paid F (@id (Format F))
    (fun x => (treeOut x.1.1 x.2.1 x.2.2).2.2.1) priceOut := by
  let h := fun x : Format F => x.2.2.1
  let a := fun k : Tick h => (k.1,k.2.val)
  let d := fun k : Tick h => height k.1
  have g := Fixed.var (F:=F) (X:=Format F)
  have p := strip_ge.pull (fun k : Tick h => k.1)
  have b : Budget (fun k : Tick h => search k.1.2.2.2.1) := fun _ => search_pos _
  have z := Fixed.var (F:=F) (X:=(Format F × ℕ) × ℕ)
  have k := z.fst.fst.snd.snd
  have m := paid_member (I:=Tick d) k z.fst.snd (row_cost z.fst.fst.fst.fst z.fst.fst.snd.fst k z.snd)
  refine Paid.tabulate (n:=h) (f:=fun x e => tab false (height x)
    (fun i => Bands.Level.Print.member x.2.2 e (atRow x.1.1 x.2.1 x.2.2 i)))
      out_bound strip_ge 1 ?_ (g.snd.snd.fst.paid id out_bound)
      ((Fixed.bit false).empty.paid id out_bound) ?_
  · intro x
    rw [Nat.cast_one,one_mul,priceOut,line,strip,mul_left_comm]
    have a : h x ≤ width x := by unfold h width;omega
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr a).trans (le_add_of_nonneg_right zero_le_one))
      (zero_le_one.trans (search_pos _))) (by positivity)
  refine Paid.tabulate (n:=d) (f:=fun k i => Bands.Level.Print.member k.1.2.2 k.2.val
      (atRow k.1.1.1 k.1.2.1 k.1.2.2 i)) p b 1 ?_
    ((Fixed.left.seq height_cost).paid a p) ((Fixed.bit false).paid a p)
    (m (fun k : Tick d => (a k.1,k.2.val)))
  intro k
  rw [Nat.cast_one,one_mul,strip]
  exact mul_le_mul_of_nonneg_right (by simp [d]) (zero_le_one.trans (search_pos _))

theorem tree_cost : Paid F (@id (Format F)) (fun x => treeOut x.1.1 x.2.1 x.2.2) priceOut := by
  have w := Fixed.var (F := F) (X := Format F)
  have l := w.snd.snd.fst
  have y := Fixed.var (F := F) (X := Format F × ℕ)
  have u := y.fst.snd.snd
  have t := cost_fee u (row_cost y.fst.fst.fst y.fst.snd.fst u y.snd)
  have n := ((Fixed.int 0).minus t).congr (fun _ => zero_sub _)
  have d := cost_len u y.snd
  exact (l.paid id out_bound).pair
    ((height_cost.payTab (.int 0) n id out_bound (fun i => (area i).2.1)).pair
    (indicator_cost.pair
      (l.payTab (.num 0) d id out_bound (fun i => (area i).1))))

theorem realize_cost : Paid F (@id (Format F)) realize priceOut := by
  have w := Fixed.var (F := F) (X := Format F)
  exact ((w.fst.fst.pair (w.fst.snd.pair w.snd.snd.fst)).paid id out_bound).pair
    (table_cost.pair tree_cost)

end

/-! A budget for the transition between adjacent scaling digits. All sizes are those reached by the same search. -/
section
open Matrix Finset Skew Phys Front Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ} {A : Mat F r p}
  {J K : Selection p} {w : Fin p → ℤ} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p (∅ : Selection r)) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {v : Addr} {x : Tableau F} {z : Depot F} {l : Ordinary.Answer}
  {d₀ : Packing.IndexStack F}
open Rounds
variable {k : ℕ} {δ : ℝ} {d : Reader F} {t : Trial F}
variable {I : Type*} {T : I → ℝ}

def linear (t : Trial F) : ℝ := (t.x.rows:ℝ) + 2*t.x.pairs + 1

end

end NR53.Branched.Tight
