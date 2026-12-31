import NR53.StackRunCell

/-! Record the summaries at the split boundaries; one evaluation of the jump for each axis and interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill.Fast
open Finset Front Phys Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r : ℕ}
  {x : File F} {d : Table} {ι : Type*} {T : ι → ℝ}

section

abbrev Index (F : Type) := Grid (Info F)
abbrev Input (F : Type) := File F × Ranges
abbrev Panel (F : Type) := Input F × Totals

def initial (x : File F) (i : ℕ) : Info F := ((x.root i,x.table.2 i),(0,0),0,0,0)

def blank (x : File F) : Index F :=
  store (fun _ _ => zero F) 0 (tab (zero F) x.width (initial x))

def put (q : Panel F) (k : ℕ) (g : Index F) :=
  let x := q.1.1
  let v := q.1.2
  store g (k+1) (tab (zero F) x.width fun i =>
    block x v q.2 k i (cut v.1 (k+1)) (g k i))

def walk (q : Panel F) := scan (blank q.1.1) (put q)
def sample (x : File F) (v : Ranges) := walk ((x,v),totals x) v.1.1

variable {v : Ranges}

theorem walk_kept (q : Panel F) (h : a ≤ b) : walk q b a = walk q a a := by
  induction b,h using Nat.le_induction with
  | base => rfl
  | succ b l ih =>
    change store (walk q b) (b+1) _ a = _
    rw [store_other _ _ (by omega),ih]

theorem initial_value (x : File F) (i : ℕ) : initial x i = state x i 0 := by
  change ((x.root i,x.table.2 i),(0,0),0,(0:ℕ),(0:F)) =
    ((x.root i,x.table.2 i),(0,0),0,0 + (if i = x.root i then (0:ℕ) else 0),0+0)
  simp

theorem Good.sample_at (g : Good x v) (e : i < x.width) (l : k ≤ v.1.1) :
    sample x v k i = state x i (cut v.1 k) := by
  rw [sample,walk_kept _ l]
  induction k with
  | zero =>
    rw [g.partition.zero]
    change store (fun _ _ => zero F) 0 (tab (zero F) x.width (initial x)) 0 i = _
    rw [store_same,tab_in _ _ e,initial_value]
  | succ k ih =>
    let q : Panel F := ((x,v),totals x)
    change store (walk q k) (k+1) (tab (zero F) x.width fun i =>
      block x v q.2 k i (cut v.1 (k+1)) (walk q k k i)) (k+1) i = _
    rw [store_same,tab_in _ _ e]
    have r : walk q k k i = state x i (cut v.1 k) := ih (Nat.le_of_succ_le l)
    rw [r]
    exact (g.state_at l (g.partition.step k l).le le_rfl e).symm

theorem Good.final_state (g : Good x v) (e : i < x.width) :
    sample x v v.1.1 i = state x i x.count := by
  rw [g.sample_at e le_rfl,g.partition.last]

end

/-! The jump and the saved record both use only a constant number of array accesses and arithmetic operations. -/
section
variable {X : Type} {y : X → File F} {v : X → Ranges} {p : X → Totals}
  {k₀ i₀ o₀ j₀ a₀ m₀ l₀ : X → ℕ} {u : X → ℤ} {f : X → F} {s : X → Info F}

theorem fixed_len (q : Fixed F y) (o : Fixed F o₀) :
    Fixed F (fun z => length (y z) (o₀ z)) :=
  (q.fst.fst.snd.snd.snd.fst.snd.get o).snd.snd.snd.fst

theorem fixed_peak (q : Fixed F y) (o : Fixed F o₀) :
    Fixed F (fun z => peak (y z) (o₀ z)) :=
  (q.fst.fst.snd.snd.snd.fst.snd.get o).fst

theorem fixed_delta (q : Fixed F y) (o : Fixed F o₀) (i : Fixed F i₀) :
    Fixed F (fun z => delta (y z) (o₀ z) (i₀ z)) :=
  ((q.fst.fst.snd.snd.snd.snd.get o).get i).sub
    ((i.eq (fixed_peak q o)).branch (.lit 1) (.lit 0))

theorem fixed_jump (i : Fixed F i₀) (j : Fixed F j₀) (m : Fixed F m₀)
    (l : Fixed F l₀) (g : Fixed F u) (a : Fixed F a₀) (b : Fixed F f) (w : Fixed F s) :
    Fixed F (fun z => jump (i₀ z) (j₀ z) (m₀ z) (l₀ z) (u z) (a₀ z) (f z) (s z)) := by
  have r := i.eq j
  have h := r.branch (w.fst.snd.plus g) (w.fst.snd.minus g)
  have c := w.snd.snd
  exact (j.pair h).pair (((w.snd.fst.fst.inc m).pair l).pair
    ((c.fst.inc a).pair ((c.snd.fst.inc (r.by_test a (.num 0))).pair (c.snd.snd.add b))))

theorem fixed_block (q : Fixed F y) (e : Fixed F v) (r : Fixed F p) (k : Fixed F k₀)
    (i : Fixed F i₀) (o : Fixed F o₀) (w : Fixed F s) :
    Fixed F (fun z => block (y z) (v z) (p z) (k₀ z) (i₀ z) (o₀ z) (s z)) := by
  have a := (e.snd.fst.get k).get i
  have t := (e.snd.snd.get k).get i
  have j := fixed_peak q (Runs.fixed_tip e.fst k)
  have c := (t.lt a).by_test (.lit 0) ((t.lt o).by_test (fixed_delta q t i) (.lit 0))
  have h := (r.get o).fst.minus (r.get a).fst
  have m := (r.get o).snd.dec (r.get a).snd
  have z := (fixed_len q (o.dec (.num 1))).clip
  exact (a.lt o).by_test (fixed_jump i j (o.dec a) z h m c w) w

end

end NR53.Branched.Refill.Fast
