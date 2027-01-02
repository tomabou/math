import NR15.Flag.StaticMass

/-! The sparse target update of LF1 can be reused verbatim for a
completed static time block. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Static
open NR53 NR15.Run Finset Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h r : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}


open scoped Classical

abbrev Action (F : Type) := Page F × Bool × Grid F

def request (a : Action F) : Replay.Change F :=
  ((targets a.1,probes a.1.1),a.2.1,a.2.2,Loom.run (input a.1))
def perform (a : Action F) :=
  if 0 < (targets a.1).1 then Replay.Change.apply (request a) else a.2.2
def signed (b : Bool) (v : F) := if b then -v else v
def effect (x : Book F) (b : Bool) (w k i j : ℕ) :=
  if kept x i w k then signed b (∑ t ∈ range w, step x (w*k+t) i j) else 0

variable {x : Book F} (u : Census x)
    {e : Bool} {G : Grid F} {z : Page F}

include u
theorem outside (d : ¬kept x i w k) (j : ℕ) :
    perform ((x,w,k),e,G) j i = G j i := by
  rw [perform]
  split
  · apply Replay.Change.outside (x:=request ((x,w,k),e,G)) u.pro
    intro a b t
    exact d (t.symm ▸ listed (z:=(x,w,k)) b)
  rfl

theorem untouched (d : ∀ l < (probes x).1, j ≠ (probes x).2 l) :
    perform ((x,w,k),e,G) j = G j := by
  rw [perform]
  split
  · exact Replay.Change.untouched (x:=request ((x,w,k),e,G)) d
  rfl

theorem acted (p : 0 < w) (g : w*k+w ≤ depth x)
    (q : j < (probes x).1) :
    perform ((x,w,k),e,G) ((probes x).2 j) i =
      G ((probes x).2 j) i + effect x e w k i ((probes x).2 j) := by
  by_cases d : kept x i w k
  · obtain ⟨a,b,t⟩ := locate u p d
    let y := (x,w,k)
    have l := Replay.Change.at_cell (x:=request (y,e,G)) b q
      (single u (show w*k < depth x by omega) rfl) u.pro
    have v : Loom.run (input y) a j =
        ∑ t ∈ range w, step x (w*k+t) i ((probes x).2 j) := by
      rw [Loom.complete b q]
      apply sum_congr rfl
      intro k h
      rw [value (z:=y) (mem_range.mp h) b]
      simp only [y,point,t]
    rw [perform,ite_eq_left (Nat.zero_lt_of_lt b),effect,ite_eq_left d,← v,← t]
    refine l.trans ?_
    simp only [Replay.Change.read,Replay.Change.cells,Replay.Change.old,
      Replay.Change.aim,Replay.Change.probe,request,signed]
    cases e <;> simp [sub_eq_add_neg,y]
  rw [outside u d,effect,ite_eq_right d,add_zero]

end NR15.Flag.Static
