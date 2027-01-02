import NR15.Flag.MachineBudget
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

def paid_reader (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ) (c k : ℕ) (r : Reader F) :=
  ∀ {I : Type} (p : I → Size) (d : I → Market.Desk F) (K : I → Grid F)
      (s : I → State F) (G : I → ℕ),
    (∀ i, Point c (p i) (d i) (K i)) → (∀ i, active ok pos c (p i) (d i) (s i)) →
    Paid F (fun i => (data (p i) (d i) (K i),s i,G i))
      (fun i => r (p i) (d i) (K i) (s i) (G i)) (fun i => rate δ k (p i))

theorem program (m : Parameters.Cover δ c k) {r : Reader F}
    (t : open_book ok pos c r) (h : paid_reader ok pos c k r) :
    Program (kit ok pos c k r) δ c := by
  refine ⟨correct m t,?_,h,?_,?_⟩
  · intro I p d K v
    exact DeskPay.start v ok pos m
  · intro I p d e a K K' s v
    exact pay_drop (ok:=ok) (pos:=pos) (P:=p) (A:=a) (G:=K) (H:=K') (L:=s) (c:=c) v
  intro I p d e a K K' s ρ v w
  exact pay_grow (ok:=ok) (pos:=pos) (P:=p) (A:=a) (G:=K) (H:=K') (L:=s) (c:=c)
    v (R:=ρ) w

end Machine
end NR15.Flag.Aux.Epoch
