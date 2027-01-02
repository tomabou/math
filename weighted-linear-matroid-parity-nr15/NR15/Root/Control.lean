import NR15.Root.Roll

/-! The numerical controller descends once per layer and visits a
layer on return only if the recursive search failed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Layers
open NR53 NR15.Run Finset RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T C A B : Finset I}
  {δ E : I → Finset I} {r : Mem ℕ}
  {m : Mem Bool} {z : Spool} {f : Forest.Data}
  {q : Mem Cell}
  {x : Stencil F} {μ : Mem ℕ} {u : Stack}
  {w : Wave}
  {c : Context F} {s t : StackTrace} {l : Layer} {y : Desk}

def turn (z : State F) : State F :=
  if z.2.2.1.2.1 = 0 then resume z.1.1 z.2.1 dark
  else finishWith z.1.1 (direct z.2.2.1.1)
def ready (z : State F) := decide (z.2.2.1.2.2.1 = 0)
def down (z : State F) := (z.1.1.1,z.2.2.1)
def up (z : State F) := (z.1.1.1,top z.2.1,z.2.2.2.1)
def go (z : State F) (v : Layer × Wave) := call z.1.1 (push z.2.1 v.1) v.2
def back (z : State F) (v : Report) :=
  if World.accept v.2 z.1.1.2 then finishWith z.1.1 (component v.2)
  else resume z.1.1 (pop z.2.1) v.1
def Turn : Row (State F) (State F) := fun z y t => 1 ≤ t ∧ y = turn z
def Go : Row (State F) (State F) :=
  fun z y t => 1 ≤ t ∧ ∃ u, Down (down z) u t ∧ y = go z u
def Back : Row (State F) (State F) :=
  fun z y t => 1 ≤ t ∧ ∃ u, Sweep (up z) u t ∧ y = back z u
def step : Row (State F) (State F) :=
  fun z y t => active z = true ∧ Engine.Fork (fun z => z.1.2)
    (Engine.Fork ready Turn Go) Back z y t

theorem pay_go : Bill F (Go (F:=F)) := by
  apply Bill.uniform
  intro I a b T h
  choose v q r using fun i => (h i).2
  have w : Budget T := fun i => (h i).1
  have z := ((show Fixed F (down (F:=F)) by circuit).paid a w).seq (pay_down.paid q)
  exact ((Paid.input.pair z).thenFixed
    (show Fixed F (fun z : State F × Layer × Wave => go z.1 z.2) by circuit) w).congr
      (fun i => (r i).symm)

theorem pay_back : Bill F (Back (F:=F)) := by
  apply Bill.uniform
  intro I a b T h
  choose v q r using fun i => (h i).2
  have w : Budget T := fun i => (h i).1
  have z := ((show Fixed F (up (F:=F)) by circuit).paid a w).seq (pay_sweep.paid q)
  exact ((Paid.input.pair z).thenFixed
    (show Fixed F (fun z : State F × Report => back z.1 z.2) by circuit) w).congr
      (fun i => (r i).symm)

theorem pay_stop : Bill F (Stopped (step (F:=F)) active) := by
  refine Bill.stop ?_ (by circuit) (fun h => ⟨h.1,h.2.1⟩)
  have h : Bill F (Turn (F:=F)) := Bill.fit turn (by circuit)
    (fun h => ⟨h.2.symm,h.1⟩)
  have p := Engine.fork (p:=fun z : State F => z.1.2) (by circuit)
    (Engine.fork (p:=ready) (by circuit) h pay_go) pay_back
  exact p.weaken 1 (fun h => ⟨_,h.2,by simp⟩)

theorem step_turn (a : w.2.2.1 = 0) :
    step (call c s w) (turn (call c s w)) 1 := by
  have h : ready (call c s w) = true := decide_eq_true a
  exact ⟨rfl,le_rfl,le_rfl,by rw [ite_eq_left h]; exact ⟨le_rfl,rfl⟩⟩

theorem step_go {v : Layer × Wave} {r : ℝ} (a : w.2.2.1 ≠ 0) (g : 1 ≤ r)
    (d : Down (c.1,w) v r) :
    step (call c s w) (go (call c s w) v) r := by
  have h : ready (call c s w) ≠ true := by simp [ready,call,a]
  exact ⟨rfl,g,g,by rw [ite_eq_right h]; exact ⟨g,_,d,rfl⟩⟩

theorem step_back {v : Report} {r : ℝ} (a : Matches (push s l) t) (g : 1 ≤ r)
    (d : Sweep (c.1,l,y) v r) :
    step (resume c t y) (back (resume c t y) v) r := by
  have h : active (resume c t y) = true := by simp [active,resume,a.prev.1]
  exact ⟨h,g,g,_,by rw [up,resume]; dsimp; rw [a.prev.2.1]; exact d,rfl⟩

end NR15.Root.DNS.Layers
