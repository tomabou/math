import NR15.Flag.SailRack
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Sail
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
open Ridge

variable {M : Fold.Panel F} {z : Mem Card} {σ τ : Mem ℕ}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {code : Epoch.Codes} {P Q : Mix.Reg F N}
    {Y : Fin N → Fin N → F} {b : ℕ}

local notation "work₀" => (Prod.mk (Ridge.index x) q.val)


local notation "chart₀" => (((Ridge.index x),σ,τ,code) : Chart F)



variable {u : Agenda F}
    {B' : Mem (Mix.Reg F N)} {v : Survey F}
    {Y₀ : Fin N → Fin N → F}
local notation "packet₀" => ((u,plan work₀) : Survey F)


def landing (p : Level.Sound N x) (s : Fin N → ℤ)
    (E : Pullback F N) (ξ : Mem ℕ) (Q : Mix.Reg F N) (Y : Fin N → Fin N → F)
    (u : Agenda F) (pick : Fold.Slot x → Fin N) (r : Fold.Slot x) (d : Bool) :=
  if d then Ordered.Flood.fringeRows x p r s E ξ
  else Bottom.arriving s ξ Q (route u r.val) p r (pick r) Y

def peers (p : Level.Sound N x) (q : Fold.Slot x) (s : Fin N → ℤ)
    (E : Pullback F N) (ξ : Mem ℕ) (Q : Mix.Reg F N) (Y : Fin N → Fin N → F)
    (u : Agenda F) (pick : Fold.Slot x → Fin N) : Mem (Mix.Reg F N) :=
  fun i => landing p s E ξ Q Y u pick (slotAt p q i) (paleAt p q i)

local notation "ports₀" => (peers p q s E ξ Q Y₀ u pick)
local notation "phase₀" => (landing p s E ξ Q Y₀ u pick)

theorem landed (g : Beat p q q₀ d n) :
    ports₀ n = phase₀ q₀ d := by rw [peers,g.loc,g.phase]

theorem entrants (g : Beat p q q₀ d n) (a : Linked p q pick) :
    Ramp.Passengers s ξ Q (Ridge.region p q pick (n+1) \ Ridge.region p q pick n)
      (ports₀ n) := by
  rw [landed g,g.finalArea a,g.initialArea]
  cases d
  · refine ⟨Y₀,sup_le le_sup_left (le_trans ?_ le_sup_right)⟩
    exact fun _ _ _ w => w.2
  exact ⟨fun i => E (Fold.gate p q₀ i) (NR53.Skew.axis F i),
    le_sup_left⟩

structure Decked (p : Level.Sound N x) (q : Fold.Slot x)
    (K : ℕ) (s : Fin N → ℤ) (E : Pullback F N) (ξ : Mem ℕ)
    (Q : Mix.Reg F N) (Y : Fin N → Fin N → F) (u : Agenda F)
    (pick : Fold.Slot x → Fin N) : Prop where
  key : ∀ i : Fin N, ξ i.val = Zone.physical K i.val
  remote : Ramp.Remote K (Ridge.rank p q) ξ Q
  linked : Ridge.Linked p q pick
  small : ∀ r, under p q r → load u r.val (Ridge.rows p q false)
  localAt : ∀ r, under p q r → ∀ d,
    Foam.Exactly p r (landing p s E ξ Q Y u pick r d) (printed u r d)

namespace Decked
variable (w : Decked p q K s E ξ Q Y₀ u pick)
include w

theorem rota :
    Ramp.Rota p q K s ξ pick Q (listing packet₀) ports₀ := by
  refine ⟨w.key,w.remote,w.linked,?_,fun i h => entrants (actual h) w.linked⟩
  intro i h
  have g := actual h
  rw [printed_at u g]
  exact w.localAt _ g.sub _

theorem sized : suited packet₀ (Ridge.rows p q false) := suit u w.small

end Decked
end NR15.Flag.Aux.Sail
