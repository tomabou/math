import NR15.Root.Debit

/-! Compilation of the four-way DFS controller. The field comparison
and its persistent cache are supplied by the selected trial.
Branching, root lookup and record concatenation are explicit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Engine
open NR53 NR15.Run NR15.Run.Forest Finset World
variable {F X Y Z : Type} [Field F] [DecidableEq F]

abbrev State (X : Type) := (ℕ × X) × World
abbrev Query (X : Type) := X × ℕ × ℕ
abbrev Reply (X : Type) := X × Report
abbrev Probe (X : Type) := Row (Query X) (Reply X)

def Fork (p : Y → Bool) (A B : Row Y Z) : Row Y Z :=
  fun y z t => 1 ≤ t ∧ if p y then A y z t else B y z t

theorem fork {p : Y → Bool} {A B : Row Y Z}
    (h : Fixed F p) (a : Bill F A) (b : Bill F B) : Bill F (Fork p A B) := by
  exact Bill.by_flag p h a b fun g => ⟨g.1,fun e => by simpa [e] using g.2,
    fun e => by simpa [e] using g.2⟩

def nextKey (w : World) : ℕ :=
  if level w = 0 then (todo w).top else (waiting w).top

def resume (w : World) (k : ℕ) :=
  if level w = 0 then World.launch w k else World.visit w k

def seek : Row (State X) (State X) := fun x y t =>
  1 ≤ t ∧ ∃ k, Lookup ((x.2.1.1,nextKey x.2),x.1.1) k t ∧
    y = (x.1,resume x.2 k)

def retreat : Row (State X) (State X) :=
  fun x y t => 1 ≤ t ∧ y = (x.1,World.retire x.2)

def ask (x : State X) : Query X := (x.1.2,(focus x.2).2.1,(loser x.2).2.1)
def parts (w : World) (r : Report) : Cell.Input := (focus w,loser w,r)

def bend (P : Probe X) : Row (State X) (State X) := fun x y t =>
  1 ≤ t ∧ ∃ z d, P (ask x) z d ∧ d ≤ t ∧
    ((loser x.2).2.2.1:ℝ) ≤ t ∧ (z.2.2.1:ℝ) ≤ t ∧
    y = ((x.1.1,z.1),splice x.2 x.2.order.1 x.2.order.2 z.2)

def move (P : Probe X) : Row (State X) (State X) :=
  Fork (fun x => decide (level x.2 = 0)) seek
    (Fork (fun x => decide ((cell x.2).1 = false)) retreat
      (Fork (fun x => decide (goal x.2 ≠ 0)) (bend P) seek))

def step (P : Probe X) : Row (State X) (State X) :=
  fun x y t => test x.2 = true ∧ move P x y t

theorem pay_seek : Bill F (seek (X:=X)) := by
  apply Bill.uniform
  intro I a b T h
  choose k u z using fun i => (h i).2
  have d : Budget T := fun i => (h i).1
  let v := fun x : State X => ((x.2.1.1,nextKey x.2),x.1.1)
  have g := ((show Fixed F v by unfold v; circuit).paid a d).seq (paid_lookup.paid u)
  let f := fun x : State X × ℕ => (x.1.1,resume x.1.2 x.2)
  exact ((Paid.input.pair g).thenFixed (show Fixed F f by unfold f; circuit) d).congr
    fun i => (z i).symm

theorem pay_retreat : Bill F (retreat (X:=X)) := by
  exact Bill.fit (fun x => (x.1,World.retire x.2)) (by circuit) fun h =>
    ⟨h.2.symm,h.1⟩

end NR15.Root.DNS.Engine
