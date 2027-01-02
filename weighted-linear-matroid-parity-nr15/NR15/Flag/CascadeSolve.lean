import NR15.Flag.CascadeStep
import NR15.Flag.CascadeWalk
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Cascade
open NR53 NR15.Run NR15.Run.Flow
variable {F X : Type} [Field F] [DecidableEq F]
    {o t n k l r : ℕ} {G G' : Grid F} {x y z : X} {a b c d : ℝ}
variable {s : List (Frame F)} {i : Frame F} {p q : State F X}
    {f : Act F X} {g : Update F X}


theorem Solve.one_le {w : Call F × X} (h : Solve f g w y a) : 1 ≤ a := by
  induction h with
  | nil _ _ _ h => exact h
  | one _ h w => exact h.trans w
  | fork => linarith

def first (w : Call F × X) : State F X × ℕ :=
  (stack w.2 [(false,w.1)],3*w.1.2.1+3)
def last (w : Call F × X) (y : X) : State F X := stack y ([] : List (Frame F))

theorem solve (v : Bill F f) (u : Bill F g) : Bill F (Solve f g) := by
  apply Bill.uniform
  intro I a b T e
  have w : Budget T := fun i => (e i).one_le
  have p := (step v u).stop (test:=live) (by circuit) Step.on
  have h : Paid F (fun i => first (a i)) (fun i => last (a i) (b i)) (fun i => T i+1) := by
    apply p.paid
    intro i
    obtain ⟨m,k,y,r,s⟩ := Solve.path (o:=(a i).1.1) (t:=(a i).1.2.1) (G:=(a i).1.2.2) (x:=(a i).2) (e i) []
    exact ⟨k,m,y,by unfold first;dsimp only;omega,rfl,add_le_add_left s _⟩
  have z : Fixed F (first (F:=F) (X:=X)) := by
    change Fixed F (fun x : Call F × X =>
      ((x.2,Stack.put (false,x.1) (Stack.empty (blank F))),3*x.1.2.1+3))
    circuit
  exact (z.paid a w).seq ((h.grow (U:=T) 2 (by intro i;push_cast;linarith [w i])).fst)
end NR15.Flag.Aux.Cascade
