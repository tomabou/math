import NR15.Flag.JournalExtra
import NR15.Flag.JournalTurnPaid

/-! A partially filled response log has exactly the same certificate
and costs as the completed one. No query from the future is required. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}
open scoped Classical
variable {e : Bool} {x : Book F} {r q : ℕ} {mass : ℕ → ℕ} {G : Grid F}

abbrev Answers (F : Type) := Mem (Grid F × Mem F)
def responses (x : Book F) : Answers F := fun t => (record x t).2.2
def fill (x : Book F) (v : Answers F) : Book F :=
  (x.1,x.2.1,fun t => ((record x t).1,(record x t).2.1,v t))

variable {v : Answers F}

theorem full (x : Book F) : fill x (responses x) = x := rfl
theorem step_fill (p : v t = responses x t) : step (fill x v) t i j = step x t i j := by
  unfold step
  change Lane.delta _ _ _ _ ((v t).1 j) ((v t).2 j) = _
  rw [p]; rfl

def Census.filled (u : Census x) (v : Answers F) : Census (fill x v) where
  single := u.single
  locate := u.locate
  pro := u.pro
  rank := u.rank
  sorted := u.sorted
  priority := u.priority
  prices := u.prices
  runs := u.runs

theorem Shape.filled (h : Shape x n r) (v : Answers F) : Shape (fill x v) n r :=
  ⟨h.cap,h.depth_le,h.rows_le,h.bound,h.probes_le,h.thin⟩

def Permit.filled (u : Permit x n r c mass) (v : Answers F) : Permit (fill x v) n r c mass where
  census := u.census.filled v
  shape := u.shape.filled v
  period := u.period
  few := u.few
  ok w k a b d := by
    have h := u.ok w k a b d
    exact ⟨⟨h.equal,h.inside,h.align⟩,fun L p => ⟨(h.ord L p).plan⟩,
      fun j y => ⟨(h.fee j y).plan⟩⟩

end NR15.Flag.Journal
