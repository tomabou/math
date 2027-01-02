import NR15.Flag.MachineDesk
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
include g v

theorem pay_focus :
    Paid F (fun i => rawIn (P i) (D i))
      (fun i => focus (world (D i)) (mounted (D i) (G i))) T := by
  let W := fun i => world (D i)
  let M := fun i => Slip.clear (mounted (D i) (G i))
  let r := fun i => profiled _ (v i).table
  let s := fun i => Level.rate (W i)
  have h : Paid F M (fun i => focus (W i) (M i)) s := by
    apply Fold.pay_slots (z:=M)
      (f:=fun i n => Bottom.select (M i,n)) (fun i => (r i).sound) (Fixed.num 0)
    · exact ((show Fixed F (Torch.number (F:=F)) by circuit).paid M
        (fun i => Level.rate_ge (W i))).congr (fun i => Torch.number_ok (r i))
    apply Bottom.paid_select (fun _ => Fold.unit_budget _)
    intro i
    let j := i.1
    let q : Fold.Slot (W j) := i.2
    change ((Fold.core (Fold.Panel.lists (mounted (D j) (G j)) q.val)).1:ℝ) ≤ Fold.unit (W j)
    rw [((r j).more q).core.card]
    exact (Nat.cast_le.mpr ((card_le_univ _).trans
      ((Fintype.card_fin _).trans_le (r j).sound.dim.ge))).trans (Fold.unit_width _)
  exact (pay_panel g v).seq (h.mono (fun i => (g i).levels (v i)))

theorem pay_stamps :
    Paid F (fun i => rawIn (P i) (D i)) (fun i => stamps (P i) (D i) (G i)) T := by
  let b := budget g
  let raw := fun i => rawIn (P i) (D i)
  have q := pay_index g v
  have l := Fixed.var.fst.fst.paid (F:=F) raw b
  have h := q.fst.fst.snd.fst
  have z := (Fixed.num (F:=F) 0).paid raw b
  have w := (Fixed.num (F:=F) 0).empty.paid raw b
  exact ((h.pair l).thenFixed (show Fixed F (fun x : ℕ × ℕ => Ridge.duration x.1 x.2) by circuit) b).pair
    (((q.pair (z.pair (w.pair w))).seq
      ((Flock.paid_clocked (fun i => (profiled _ (v i).table).sound)).mono
        (fun i => (g i).levels (v i)))).pair (pay_focus g v))

theorem pay_plate :
    Paid F (fun i => rawIn (P i) (D i))
      (fun i => (Flock.labels (D i).n (world (D i)) (labels (P i) (D i)) (codes (P i) (D i)),
        Ridge.extentCount (world (D i)))) T := by
  have h := (paid_world g v).thenFixed
    (show Fixed F (fun x : Cabinet F => Level.count x) by circuit) (budget g)
  have m := ((paid_size g v).pair h).thenFixed
    (show Fixed F (fun x : ℕ × ℕ => min x.1 x.2) by circuit) (budget g)
  exact ((paid_size g v).pair (m.pair ((pay_labels g v).pair (pay_codes g v)))).pair
    (pay_index g v).fst.fst.snd.fst

theorem pay_lists :
    Paid F (fun i => rawIn (P i) (D i))
      (fun i => Vessel.lists (world (D i)) (mounted (D i) (G i))) T :=
  (pay_panel g v).seq (Vessel.paid_lists (M:=fun i => Slip.clear (mounted (D i) (G i)))
    (fun i => (profiled _ (v i).table).sound) (budget g)
    (fun i => Torch.clock_ok (M:=mounted (D i) (G i)) (profiled _ (v i).table))
    (fun i => (g i).plan (v i)) (fun i => (g i).levels (v i)))

omit v
variable (x : ∀ i, Cycle c (P i) (D i)) (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ)
theorem pay_control :
    Paid F (fun i => (rawIn (P i) (D i),(x i).L))
      (fun i => Sparse.setup' ((x i).scene ok pos).settings) T := by
  have a := Fixed.var.paid (F:=F) (fun i => (rawIn (P i) (D i),(x i).L)) (budget g)
  have v := fun i => (x i).v
  have j := a.fst.seq (pay_index g v)
  have m := a.fst.seq (pay_panel g v)
  have w := (a.fst.seq (paid_world g v)).thenFixed
    (show Fixed F (fun x : Cabinet F => Level.count x) by circuit) (budget g)
  have r := j.pair (a.snd.snd.fst.pair (a.snd.snd.snd.pair (a.fst.seq (pay_codes g v))))
  exact (a.fst.seq (pay_plate g v)).pair
    ((r.pair (m.pair w)).pair
    ((a.fst.seq (pay_lists g v)).pair (a.fst.fst.seq (settings g))))

theorem pay_trials :
    Paid F (fun i => rawIn (P i) (D i)) (fun i => Torch.paired (double (P i) (D i) (x i).K)) T := by
  have v := fun i => (x i).v
  have y := ((pay_lists g v).fst.pair (pay_keys g v)).pair (pay_labels g v)
  exact y.seq (Torch.paid_paired (budget g) (fun i => (g i).trial (x i)))

end DeskPay
end NR15.Flag.Aux.Epoch
