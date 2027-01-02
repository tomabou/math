import NR15.Flag.StaticExtra

/-! Static replay of the block timing rule. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Static
open NR53 NR15.Run Finset Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}
open scoped Classical
variable {e : Bool} {x : Book F} {r q : ℕ} {mass : ℕ → ℕ} {G : Grid F}

abbrev Answers (F : Type) := Mem (Grid F)
def responses (x : Book F) : Answers F := fun t => (record x t).2
def fill (x : Book F) (v : Answers F) : Book F :=
  (x.1,x.2.1,fun t => ((record x t).1,v t))

variable {v : Answers F}

theorem full (x : Book F) : fill x (responses x) = x := rfl
theorem step_fill (p : v t = responses x t) : step (fill x v) t i j = step x t i j := by
  change (choice x t i).2 * v t j (choice x t i).1 = _
  rw [p]; rfl

def Census.filled (u : Census x) (v : Answers F) : Census (fill x v) where
  single := u.single
  locate := u.locate
  pro := u.pro
  rank := u.rank
  priority := u.priority

end NR15.Flag.Static
