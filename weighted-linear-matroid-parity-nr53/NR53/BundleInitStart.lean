import NR53.BundleWalkerInput
import NR53.SilentReadOffice
import NR53.WaitMarksPrograms

/-! The four initial conditions on the given book, heads, opening list and union directory. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {tips : Mem ℕ} {roots : Ids}

structure Opening (c : w.ScanEnv) (tips : Mem ℕ) (roots : Ids) : Prop where
  heads : w.HeadsAt c.ρ tips
  list : Log.Listed roots w.openingRoots
  shape : c.J = c.height
  room : c.tree.1.2 + 3*n < OrderTree.limit c.J
  links : logFactor (Fintype.card w.peel.Tops) ≤ c.β

def raw (c : w.ScanEnv) (tips : Mem ℕ) := tabletStart (F:=F) c.J c.tree c.saved c.pins tips

def onset (c : w.ScanEnv) (roots : Ids) : Log.Onset F :=
  (printer x n c.β c.J c.tree,roots,c.events)

def ready (c : w.ScanEnv) (tips : Mem ℕ) (roots : Ids) : Pause F :=
  ((c.raw tips,Log.firstMarks (c.onset roots)),emptySides)

theorem Opening.house (p : Opening c tips roots) :
    w.Houses c.ρ 0 0 emptyNames (Delayed.Desk.init w.afterHubs) c.allocated c.β (c.raw tips) :=
  w.house_start c.file p.heads _ _ p.links

theorem Opening.account (p : Opening c tips roots) :
    w.Account c.events c.β (w.eligible c.ρ c.Z 0) (Delayed.Desk.init w.afterHubs)
      (parked c.chart (c.raw tips) (Reserve.seed x.1.1.1.1.1.2 c.events)) 0 c.V := by
  have g := w.initial_good c.V c.ρ c.Z
  refine ⟨⟨⟨.nil,w.as_office g.frame p.house c.valid,fun _ v => False.elim v,?_⟩,?_⟩,g,?_⟩
  · have v : orderedCost (setup x n c.β) (Posted.nil : Posted F (Fin n)) = 0 :=
      sum_eq_zero fun _ h => False.elim (issued_mem.mp h)
    simp only [Delayed.Desk.init,v,mul_zero]
    exact More.refl _
  · rw [w.eligible_zero]
    exact ⟨fun _ h => False.elim (Bool.noConfusion h),fun _ h => False.elim h.1⟩
  simpa using Delayed.due_le w.afterHubs (Delayed.Desk.init w.afterHubs)

end NR53.Front.Look.ScanEnv
