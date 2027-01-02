import NR15.Domino.Bridge
import NR15.Boat.Package
import NR15.Mast.Resume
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
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}
variable {B : I → Mem ℕ} {U : I → ℕ}

open NR15.Boat NR15.Root.High.Logbook
variable {q : Run x} {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}

abbrev entry (x : Attempt F c) := Renew.page (t₁ x) (s₁ x) (reply x)
abbrev wide₀ (x : Attempt F c) := Digit.width (s₁ x)
abbrev rank₀ (x : Attempt F c) := Digit.height (s₁ x)
abbrev Origin (x : Attempt F c) := Layout (t₁ x).pairs (cash x).live (wide₀ x)
abbrev board₀ (x : Attempt F c) := (s₁ x).1.2.2.1.2.1
abbrev raw₀ (x : Attempt F c) := readable (wide₀ x) (board₀ x)
abbrev book₀ (x : Attempt F c) := (s₁ x).1.2.2.1.2.2
abbrev tree₀ (x : Attempt F c) := Branched.start (warehouse (s₁ x)) 0
abbrev flips (x : Attempt F c) := (cash x).chosen ∆ occupied x

structure OriginMap (q : Run x) where
  old : Origin x
  id : Names old (book₀ x)
  e : Fin (wide₁ x) ↪ Fin (wide₀ x)
  map : Contact.Wires (Bay.entry x) old (Branched.layout q.z.τ) (flips x) e

theorem Run.source (q : Run x) : Nonempty (OriginMap q) := by
  have g := x.v.marked.permitted x.correct
  obtain ⟨a,_,_,h,_⟩ := Mast.ports g x.valid.clean
  obtain ⟨e,i⟩ := Contact.bridge g.initial.full (Mast.original g x.valid.clean)
    (Renew.masks (t₁ x) (reply x)) g.changes (Bay.entry x) rfl rfl h
    (b:=Branched.layout q.z.τ) rfl q.z.e.job.holds.names
  exact ⟨a,h,e,i⟩


end NR15.Bay
