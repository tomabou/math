import NR15.Flag.QuayCard

/-! Materialize all real and temporary partners in linear time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR53 NR53.Phys NR53.Phys.Bands NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run
open NR15.Tier.Wire.Reader (cabinet)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  (d : Market.Desk F) (gate : ℕ)
  {M : Fold.Panel F}


open Numerical
variable {a : ι → Market.Desk F} (b : Budget T) (g : ∀ i, Room (a i) (T i))
include b g

theorem paid_install :
    Paid F (fun i => card (a i)) (fun i => installed (a i)) T := by
  have k : Fixed F (fun x : CardData × ℕ =>
    if x.1.2.1.2 x.2 then x.1.2.1.1 x.2 else x.1.1) := by circuit
  exact pay_scatter Fixed.var.fst k Fixed.var.snd Fixed.var.snd.snd b (fun i => (g i).width)

theorem paid_names :
    Paid F (fun i => basic (a i)) (fun i => names (a i)) T := by
  let X := CardData × Mem ℕ
  have h : Fixed F (fun w : X × ℕ =>
    if w.1.1.2.1.2 w.2 then w.1.1.2.1.1 w.2 else w.1.2 w.2) := by circuit
  have u := paid_card b g
  exact ((u.pair (u.seq (paid_install b g))).seq
    (Fixed.var.fst.fst.payTab (.num 0) h _ b (fun i => (g i).width))).pair (paid_tags b g).snd

abbrev Req (F : Type) := Market.Request F × Fold.Panel F × ℕ
def request (M : Fold.Panel F) : Req F := (basic d,M,gate)

variable {K : ι → Fold.Panel F} {G : ι → ℕ}
theorem paid_call :
    Paid F (fun i => request (a i) (G i) (K i)) (fun i => call (a i) (G i) (K i)) T := by
  have x := Paid.input (F:=F) (a:=fun i => request (a i) (G i) (K i)) (T:=T)
  have q := x.fst.seq (paid_n b)
  have y := x.fst.seq (paid_solo b g)
  have h : Paid F (fun i => request (a i) (G i) (K i)) (fun i => dark (a i)) T :=
    (x.fst.seq (paid_start b)).thenFixed
      (show Fixed F (fun z : Cabinet F => Level.count z) by circuit) b
  have t := ((q.pair (h.pair x.snd.snd)).pair ((x.snd.fst.thenFixed
    (show Fixed F (fun z : Fold.Panel F => (Fold.Panel.cabinet z).1.1.1.1.2.1) by circuit) b).pair y)).seq
      (paid_flags b (fun i => (g i).width) (fun i => (g i).count))
  have j := x.fst.fst.thenFixed (show Fixed F (fun z : NR53.Input F => z.pairs) by circuit) b
  exact (x.snd.fst.pair (q.pair (h.pair j))).pair t

end NR15.Flag.Ordered.Bottom.Pass.Harbor
