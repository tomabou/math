import NR15.Flag.MachineHold
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run NR15.Flag.Numerical
open Vessel Vessel.Win
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F} {p : Size} {J : Relay.Solver F}
    {a : Change d e}
open NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags Module
open NR15.Flag.Aux.Ridge
variable {ok : NR15.Root.TF.Sound F J} {pos : 0 < δ}
variable {u : Archive ok pos c p d}
namespace Machine
variable {X Y : State F} {ρ : Table F}
abbrev Reader (F : Type) [Field F] [DecidableEq F] :=
  Size → Market.Desk F → Grid F → State F → ℕ → Mixed.Display F

def kit (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ) (c k : ℕ) (r : Reader F) : Kit F where
  X := State F
  k := k
  invariant := active ok pos c
  credit := credit ok pos c
  start := start ok pos c
  read := r
  drop p {_ _} a K K' X := (before ok pos c p a K K' X).1
  grow p {_ _} a K K' X ρ := (after ok pos c p a K K' X ρ).1
  probes p {_ _} a K K' X := (before ok pos c p a K K' X).2.1
  spent p {_ _} a K K' X := (before ok pos c p a K K' X).2.2
  used p {_ _} a K K' X ρ := (after ok pos c p a K K' X ρ).2

def open_book (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ) (c : ℕ) (r : Reader F) :=
  ∀ p d K X G, Point c p d K → active ok pos c p d X →
    ∃ w : Market.Hybrid F, Agrees d G w ∧ w.w = r p d K X G

theorem correct (m : Parameters.Cover δ c k) {r : Reader F} (t : open_book ok pos c r) :
    Correct (kit ok pos c k r) δ c := by
  refine ⟨?_,?_,t,?_,?_⟩
  · intro p d K h
    obtain ⟨u,_,z⟩ := opened ok pos h
    exact ⟨u,z⟩
  · intro p d X h
    have w : active ok pos c p d X := h
    exact Parameters.equity_bound (best w).x.v.toSized m _
  · intro p d e a K K' X h
    have v : permit ok pos c p a K K' X := h
    change 1 ≤ (before ok pos c p a K K' X).2.2 ∧
      Printed k p a (before ok pos c p a K K' X).2.1 (before ok pos c p a K K' X).1
    rw [v.first]
    exact ⟨v.wages,v.prune.printed (m.size p v.1.toSized)⟩
  intro p d e a K K' X ρ h l
  have v : permit ok pos c p a K K' X := h
  exact v.correct m (ρ:=ρ) l

end Machine
end NR15.Flag.Aux.Epoch
