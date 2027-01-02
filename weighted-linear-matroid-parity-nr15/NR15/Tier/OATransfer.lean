import NR15.Tier.OAPrepare
import NR15.Root.Entrance
/-! Every saturated odd section is a direct transfer with an empty
distinguished star and zero auxiliary price. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA.Transform
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open NR15.Run
open NR15.Root.TF (Request)
open NR15.Root.Loom (Package)
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ e : I → ℕ} {χ : I → Bool} {f : I → F}
  {A : Sequence I F} {x : Input F} {n : ℕ}


abbrev Program (F : Type) [Field F] [DecidableEq F] := Root.Index.Job F (Request F) (Package F)

def form (x : Input F) : Request F :=
  Root.TF.request x.1.1 x.1.2 x.2.1 (fun _ => 0) x.2.2 false 0

def take (y : Package F) : Local F := (y.1.1,Wires.arms y.1)

def run (j : Program F) : Root.Index.Job F (Input F) (Local F) :=
  ((Root.Index.Job.step form (by unfold form Root.TF.request; circuit)).seq j).seq
    (Root.Index.Job.step take (by unfold take Wires.arms; circuit))

def service (j : Program F) : Service F :=
  fun x r b => ∃ n, (run j).Runs x r n ∧ (n:ℝ) ≤ b

theorem billed (j : Program F) : Bill F (service j) := (run j).pay

theorem runs (j : Program F) {y : Package F} {t : ℝ}
    (h : j.Runs (form x) y n) (l : (n:ℝ) ≤ t) : service j x (take y) t := by
  have p := j.pos h
  exact ⟨n,⟨y,⟨form x,⟨rfl,p⟩,h⟩,rfl,p⟩,l⟩

theorem valid (u : Full K h e χ f ρ x) :
    Root.TF.Valid K h f ρ ∅ e χ 0 (form x) := by
  refine ⟨u.actual,u.stars,u.source,u.order,fun _ => rfl,u.top,rfl,u.graded,?_,u.single,?_,
    u.ranked,u.fill,u.pin⟩
  · intro i j _
    simp
  exact ⟨0,fun _ _ => rfl⟩

end NR15.Tier.OA.Transform
