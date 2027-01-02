import NR15.Pier.Home
import NR15.Bridge.Resume
import NR15.Pier.Pivot
import NR15.Cone.Pivot
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
variable {x : Attempt F c}

section
variable (a : Attempt F c)
abbrev reply := Crest.answer (t₁ a) (s₁ a) a.o
abbrev ground := Crest.pivot (t₁ a) (s₁ a) a.o
abbrev terms := (ground a).1.2.2.1
abbrev wide₁ := Digit.width (ground a)
abbrev rank₁ := Digit.height (ground a)
abbrev turn₁ := a.v.j + 1
abbrev axis := (s₁ a).2.1
abbrev alloc := (reply a).1
abbrev live := chosen (t₁ a).rows (reply a).2
abbrev cash := (t₁ a).read (s₁ a)
abbrev field := Branched.start (warehouse (ground a)) 0
abbrev matrix := (terms a).2.1
abbrev poi := (terms a).2.2
abbrev labels := rootsOf (t₁ a).rows (t₁ a).pairs (warehouse (ground a)) (poi a) (reply a)
abbrev Task := Reprice.Task (Ordinary.Name (t₁ a).pairs (live a)) (wide₁ a)
abbrev scale₁ := Glide.scale (t₁ a) (ground a) (turn₁ a)
abbrev limit := life (t₁ a) (turn₁ a)
abbrev reach₁ := reach (t₁ a) (turn₁ a)
abbrev block := Glide.batch (t₁ a)
abbrev fund := buffer (t₁ a)
abbrev mask := Shoal.mask (t₁ a).pairs (t₁ a).rows (wide₁ a) (poi a) (reply a).2 (axis a) (alloc a)
abbrev Mat₁ := Matrix (Fin (wide₁ a)) (Fin (wide₁ a)) F
abbrev Lin₁ := (Fin (wide₁ a) → F) →ₗ[F] (Fin (wide₁ a) → F)

theorem saved : Digit.Stored (t₁ a).array.matrix (t₁ a).charge ((t₁ a).read (ground a)) (ground a) :=
  (a.v.marked.permitted a.correct).stored
instance nonzero : NeZero (wide₁ a) := Crest.width_pos (t:=t₁ a) (saved a)
end

structure Case (a : Attempt F c) where
  τ : Task a
  K : Mat₁ a
  M : Lin₁ a
  e : Bridge.Event τ (t₁ a).array.matrix (t₁ a).charge (cash a).dual
    (chosen (t₁ a).pairs (alloc a)) (reply a) (axis a) (alloc a) 0 (terms a) K M

theorem hasCase (a : Attempt F c) : Nonempty (Case a) := by
  obtain ⟨τ,K,M,e⟩ := Bridge.pivot a.v.marked a.correct 0
  exact ⟨⟨τ,K,M,e⟩⟩

end NR15.Bay
