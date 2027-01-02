import NR15.Flag.MachineBuild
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
namespace DeskPay
open Parameters
open Ordered.Pale
variable {I : Type} {T : I → ℝ} {P : I → Size} {D E : I → Market.Desk F}
    {G H : I → Grid F} {L : I → Labels}
    (g : ∀ i, Fund c (P i) (T i))
    (v : ∀ i, Point c (P i) (D i) (G i))
variable (x : ∀ i, Cycle c (P i) (D i)) (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ)
    {M : I → Ramp.Rack.ListAt}
    {z : ∀ i, Contour ((x i).scene ok pos)} (m : ∀ i, (z i).describes 0 (M i))

theorem still {X : Type} : Fixed F (fun _ : X => Sparse.state ∘ (blank F).2.2.2) :=
  fixed_blank.snd.snd.snd

include g

theorem pay_leaves :
    Paid F P (fun i => leaves (total (P i))) T :=
  Fixed.var.fst.payTab (show Fixed F (fun _ : Size => TagTree.leaf 0) by circuit)
    (show Fixed F (fun v : Size × ℕ => TagTree.leaf v.2) by circuit)
    P (budget g) (fun i => (g i).size)

theorem span :
    Paid F (fun i => rawIn (P i) (D i))
      (fun i => ((x i).scene ok pos).duration) T := by
  let r := fun i => rawIn (P i) (D i)
  have d := (pay_index g (fun i => (x i).v)).fst.fst.snd.fst
  exact ((Fixed.var.fst.fst.paid (F:=F) r (budget g)).pair d).thenFixed
    (show Fixed F (fun u : ℕ × ℕ => Zone.step u.1*u.2) by circuit) (budget g)

abbrev FrontArgs (F : Type) :=
  (RawIn F × Labels) × Sweep.Past F × TagTree.Array × Ramp.Rack.ListAt × Mem ℕ × Table F

def entry (x : Cycle c p d) (h : Sweep.Past F) (Z : TagTree.Array)
    (M : Ramp.Rack.ListAt) (A : Mem ℕ) (ρ : Table F) : FrontArgs F :=
  ((rawIn p d,x.L),Sparse.prior' h,Z,M,A,ρ)

include m in
theorem pay_forward {A : I → Mem ℕ} {ρ : I → Table F}
    {h : I → Sweep.Past F} {Z : I → TagTree.Array} :
    Paid F (fun i => entry (x i) (h i) (Z i) (M i) (A i) (ρ i))
      (fun i => Sparse.depart ((x i).forward ok pos (Z i) (h i) (M i) (A i) (ρ i))) T := by
  have b := budget g
  let u := fun i => entry (x i) (h i) (Z i) (M i) (A i) (ρ i)
  have a := (Fixed.var (F:=F)).paid u b
  have c := a.fst.seq (pay_control g x ok pos)
  have j := a.fst.fst.seq (span g x ok pos)
  have w := (a.fst.fst.pair a.snd.snd.snd).seq (pay_build g x ok pos m)
  have f := (fixed_blank.paid u b).fst.pair (a.snd.snd.fst.pair
    ((a.fst.fst.seq (pay_trials g x)).pair (still.paid u b)))
  exact (((c.pair a.snd.fst).pair ((Fixed.num 0).paid u b)).pair
    (f.pair (a.snd.snd.snd.fst.pair w))).pair j

end DeskPay
end NR15.Flag.Aux.Epoch
