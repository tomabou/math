import NR53.TieLabMidAscentLoop
import NR53.TieLabMidTrialMoves
import NR53.TieLabMidTrialNew
import NR53.TileCore

/-! A probe update uses one pivot entry and one coefficient. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Transit
open Front Phys Phys.Reader Branched Postorder Postorder.Split
open Postorder.Split.Pages.Compressed Contacts.Remap NR53.Repair.Actual.Forest
open Phys.Reader.Collect.Balance
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
  {u : X → Moves F} {v : X → Grid F} {op : X → Sparse.Diagonal F} {h : X → Bool}
  {i j k : X → ℕ} {U : I → ℝ} {n q R : ℕ}

theorem fixed_move (w : Fixed F u) (b : Fixed F h) (a : Fixed F k)
    (g : Fixed F v) (y : Fixed F i) (z : Fixed F j) :
    Fixed F (fun x =>
      v x (i x) (j x) + (if h x then 0 - (u x).2.2 (k x) (j x)
        else (u x).2.2 (k x) (j x)) * v x (i x) ((u x).2.1 (k x))) := by
  have t := (w.snd.snd.get a).get z
  have l := g.get y
  exact (l.get z).add ((b.branch ((Fixed.lit 0).sub t) t).mul (l.get (w.snd.fst.get a)))

theorem fixed_direction (b : Fixed F h) (m : Fixed F i) (s : Fixed F j) :
    Fixed F (fun x => Sparse.turnAt (h x) (i x) (j x)) :=
  b.branch s ((m.dec (.num 1)).dec s)

theorem box (R n : ℕ) :
    (R:ℝ) ≤ Pencil.turnCost n R ∧ (n:ℝ) ≤ Pencil.turnCost n R ∧
      (R:ℝ)*n ≤ Pencil.turnCost n R :=
  box_le (Nat.succ_pos R) (Nat.succ_pos n) (Nat.le_succ _) (Nat.le_succ _)
    (by simp [Pencil.turnCost])

def bill (n R q : ℕ) := ((q:ℝ)+1)*Pencil.turnCost n R

theorem floor_le (n R q : ℕ) : Pencil.turnCost n R ≤ bill n R q :=
  le_mul_of_one_le_left (zero_le_one.trans (Pencil.turn_pos _ _)) (by simp)

theorem bill_pos (n R q : ℕ) : 1 ≤ bill n R q :=
  (Pencil.turn_pos _ _).trans (floor_le ..)

/-! Transport all probe columns through each pivot interval. -/
abbrev MoveSet (F : Type) := (Moves F × ℕ × Bool) × Grid F

theorem paid_moves (r : I → MoveSet F) :
    Paid F r (fun i => applyMoves (r i).1.1 (r i).1.2.1 (r i).1.2.2 (r i).2)
      (fun i => bill (r i).1.1.1.1 (r i).1.2.1 (r i).1.1.1.2) := by
  let q := fun i => (r i).1.1.1.2
  let n := fun i => (r i).1.1.1.1
  let R := fun i => (r i).1.2.1
  let S := fun i => part (r i).1.1 (R i) (r i).1.2.2 (q i) (r i).2
  have u : Budget (fun i => Pencil.turnCost (n i) (R i)) := fun _ => Pencil.turn_pos _ _
  have h : Budget (fun i => bill (n i) (R i) (q i)) := fun _ => bill_pos _ _ _
  refine Paid.loop (n:=q) (s:=S) h u 1 ?_ Paid.input.fst.fst.fst.snd Paid.input.snd ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (u.nonneg i)
  let A := (MoveSet F × ℕ) × Grid F
  have g := Fixed.var (F:=F) (X:=A)
  have w := Fixed.var (F:=F) (X:=(A × ℕ) × ℕ)
  have a := w.fst.fst.fst.fst.fst
  have b := fixed_direction a.snd.snd a.fst.fst.snd w.fst.fst.fst.snd
  have c := fixed_move a.fst a.snd.snd b w.fst.fst.snd w.fst.snd w.snd
  let Z := fun j : Tick q => ((r j.1,j.2.val),S j.1 j.2.val)
  have p := g.fst.fst.fst
  exact p.snd.fst.payRect p.fst.fst.fst c Z (u.pull (fun j : Tick q => j.1))
    (fun _ => box _ _)

/-! Reindex the trial block after the local diagonal map. -/
theorem fixed_reindex (w : Fixed F op) (g : Fixed F v) (y : Fixed F i) (z : Fixed F j) :
    Fixed F (fun x => (op x (j x)).2.1 * v x (i x) (j x) +
      (op x (j x)).2.2 * v x (i x) (op x (j x)).1) := by
  have t := w.get z
  have l := g.get y
  exact (t.snd.fst.mul (l.get z)).add (t.snd.snd.mul (l.get t.fst))

abbrev Renumber (F : Type) := (ℕ × ℕ) × Sparse.Diagonal F × Grid F

theorem paid_reindex (r : I → Renumber F) :
    Paid F r (fun i => reindex (r i).1.1 (r i).1.2 (r i).2.1 (r i).2.2)
      (fun i => Pencil.turnCost (r i).1.1 (r i).1.2) := by
  have g := Fixed.var (F:=F) (X:=Renumber F)
  have w := Fixed.var (F:=F) (X:=(Renumber F × ℕ) × ℕ)
  have c := fixed_reindex w.fst.fst.snd.fst w.fst.fst.snd.snd w.fst.snd w.snd
  exact g.fst.snd.payRect g.fst.fst c r (fun _ => Pencil.turn_pos _ _) (fun _ => box _ _)

/-! Complete both directions of change of basis on exactly the charged rectangle. -/
abbrev Bridge (F : Type) := (ℕ × Moves F × Moves F) × Sparse.Diagonal F × Grid F

theorem paid_transfer (r : I → Bridge F)
    (l : ∀ i, bill (r i).1.2.1.1.1 (r i).1.1 (r i).1.2.1.1.2 ≤ U i)
    (t : ∀ i, bill (r i).1.2.2.1.1 (r i).1.1 (r i).1.2.2.1.2 ≤ U i) :
    Paid F r (fun i => transfer (r i).1.1 (r i).1.2.1 (r i).1.2.2
      (r i).2.1 (r i).2.2) U := by
  have h : Budget U := fun i => (bill_pos ..).trans (l i)
  have a := Paid.input (F:=F) (a:=r) (T:=U)
  have b := a.fst.snd.fst
  have c := a.fst.snd.snd
  have k := a.fst.fst
  have q := ((b.pair (k.pair ((Fixed.bit false).paid r h))).pair a.snd.snd).seq
    ((paid_moves _).mono l)
  have w := ((b.fst.fst.pair k).pair (a.snd.fst.pair q)).seq
    ((paid_reindex _).mono (fun i => (floor_le ..).trans (l i)))
  exact ((c.pair (k.pair ((Fixed.bit true).paid r h))).pair w).seq ((paid_moves _).mono t)

/-! Use the recorded unique exceptional pivot-axis entry of each new range. -/
section
variable {a : X → Splice.Strip F}

theorem fixed_nextPin (w : Fixed F a) (s : Fixed F k) :
    Fixed F (fun x => pinAt (a x).1 (a x).2.1 (k x)) :=
  (w.fst.snd.fst.snd.get (Runs.fixed_tip w.snd.fst s)).fst

theorem fixed_single (w : Fixed F a) (m : Fixed F j) (s : Fixed F k) (l : Fixed F i) :
    Fixed F (fun x => single (j x) (a x).1 (a x).2.1 (a x).2.2 (k x) (i x)) := by
  have o := w.snd.snd.get ((s.times m).inc l)
  have t := w.snd.fst.snd
  exact (o.lt (t.get s).snd).branch (.lit 0)
    ((o.lt (t.get (s.inc (.num 1))).snd).branch ((w.fst.snd.snd.get o).get l) (.lit 0))

theorem paid_future (r : I → ℕ × Splice.Strip F) :
    Paid F r (fun i => future (r i).1 (r i).2)
      (fun i => Pencil.turnCost (r i).1 (r i).2.2.1.1) := by
  let Y := ℕ × Splice.Strip F
  let U := fun i => Pencil.turnCost (r i).1 (r i).2.2.1.1
  have h : Budget U := fun _ => Pencil.turn_pos _ _
  have p := Fixed.var (F:=F) (X:=Y)
  have w := Fixed.var (F:=F) (X:=Y × ℕ)
  have g := Fixed.var (F:=F) (X:=(Y × ℕ) × ℕ)
  have l := p.snd.snd.fst.fst
  have t := l.payTab (.num 0) (fixed_nextPin w.fst.snd w.snd) r h (fun _ => (box _ _).1)
  have v := g.fst.fst
  have f := (g.snd.eq (fixed_nextPin v.snd g.fst.snd)).branch (.lit 0)
    (fixed_single v.snd v.fst g.fst.snd g.snd)
  exact ((p.fst.pair l).paid r h).pair (t.pair (l.payRect p.fst f r h (fun _ => box _ _)))

end

/-! Compute old block displacements from two charged samples. -/
section
variable {v₀ : X → Pages.Compressed.Lists F} {b₀ : X → Pages.Book F}

theorem fixed_pivots (w : Fixed F v₀) (s : Fixed F k) :
    Fixed F (fun x => pivots (v₀ x) (k x)) := by
  have h := w.snd.snd.get (w.fst.snd.snd.snd.get s).fst
  exact (w.fst.fst.fst.snd.fst.snd.get h).fst

theorem fixed_displacement (w : Fixed F v₀) (p : Fixed F b₀) (s : Fixed F k) (l : Fixed F i) :
    Fixed F (fun x => displacement (v₀ x) (b₀ x) (k x) (i x)) := by
  have t := w.fst.snd.snd.snd
  exact ((p.get (t.get (s.inc (.num 1))).snd).get l).snd.sub
    ((p.get (t.get s).snd).get l).snd

theorem paid_priorRows (r : I → Pages.Compressed.Lists F × Pages.Book F) :
    Paid F r (fun i => priorRows (r i).1 (r i).2)
      (fun i => Pencil.turnCost (r i).1.1.1.width (r i).1.1.2.2.1) := by
  let Y := Pages.Compressed.Lists F × Pages.Book F
  let U := fun i => Pencil.turnCost (r i).1.1.1.width (r i).1.1.2.2.1
  have h : Budget U := fun _ => Pencil.turn_pos _ _
  have p := Fixed.var (F:=F) (X:=Y)
  have w := Fixed.var (F:=F) (X:=Y × ℕ)
  have g := Fixed.var (F:=F) (X:=(Y × ℕ) × ℕ)
  have l := p.fst.fst.snd.snd.fst
  have n := p.fst.fst.fst.fst.snd.fst.fst
  have t := l.payTab (.num 0) (fixed_pivots w.fst.fst w.snd) r h (fun _ => (box _ _).1)
  have v := g.fst.fst
  have f := (g.snd.eq (fixed_pivots v.fst g.fst.snd)).branch (.lit 0)
    (fixed_displacement v.fst v.snd g.fst.snd g.snd)
  exact ((n.pair l).paid r h).pair (t.pair (l.payRect n f r h (fun _ => box _ _)))

end

end NR53.Repair.Actual.Middle.Transit
