import NR15.Flag.RidgeBill
import NR15.Flag.MachineFund2
import NR15.Flag.MachineKit
import NR53.RatioNatural
import NR15.Flag.CapePay
import NR15.Flag.TorchSum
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

def rawIn (p : Size) (d : Market.Desk F) := (p,basic d)
abbrev RawIn (F : Type) := Size × Market.Request F

include g
theorem budget : Budget T := fun i => (g i).enough
theorem ample {n : I → ℕ} (h : ∀ i, n i ≤ total (P i)+1) (i) :
    (logFactor (n i):ℝ) ≤ T i := by
  refine (Nat.cast_le.mpr ?_).trans (g i).small
  refine (Nat.log_le_self 2 (n i+2)).trans ?_
  have := (g i).toSized.pos
  have := h i
  omega

theorem settings :
    Paid F P (fun i => (Parameters.spread c (P i)*radius (P i),Parameters.levels (P i))) T := by
  have t := (Fixed.var (F:=F) (X:=Size))
  have w : Paid F P (fun i => logFactor (total (P i))) T :=
    (t.fst.asInt.paid P (budget g)).seq (NR53.paid_log F _ (budget g) (ample g (fun _ => Nat.le_succ _)))
  have u : Paid F P (fun i => logFactor (total (P i)+1)) T :=
    ((t.fst.inc (Fixed.num 1)).asInt.paid P (budget g)).seq
      (NR53.paid_log F _ (budget g) (ample g (fun _ => le_rfl)))
  have v := w.thenFixed (Interval.fixed_power (F:=F) c) (budget g)
  have y := u.thenFixed (Interval.fixed_power (F:=F) 6) (budget g)
  have j : Fixed F (fun x : ℕ × ℕ × ℕ × ℕ =>
      let a := 1073741824*x.2.2.2+6
      ((18*a+2)*(2*x.2.1+1)+11 + 36*a+12+(c+1)+18*((c+1)*x.2.2.1+10))*x.1) := by
    let r := Fixed.var (F:=F) (X:=ℕ × ℕ × ℕ × ℕ)
    let a := ((Fixed.num 1073741824).times r.snd.snd.snd).inc (Fixed.num 6)
    let b := ((((Fixed.num 18).times a).inc (.num 2)).times
      (((Fixed.num 2).times r.snd.fst).inc (.num 1))).inc (.num 11)
    let d := (((b.inc ((Fixed.num 36).times a)).inc (.num 12)).inc (.num (c+1))).inc
      ((Fixed.num 18).times (((Fixed.num (c+1)).times r.snd.snd.fst).inc (.num 10)))
    exact d.times r.fst
  exact (((t.snd.snd.paid P (budget g)).pair (w.pair (v.pair y))).thenFixed j (budget g)).pair w

include v

theorem paid_size :
    Paid F (fun i => rawIn (P i) (D i)) (fun i => (D i).n) T :=
  (Fixed.var.snd.paid _ (budget g)).seq (paid_n (budget g))

theorem paid_world :
    Paid F (fun i => rawIn (P i) (D i)) (fun i => Uncut.thin (world (D i))) T :=
  (Fixed.var.snd.paid _ (budget g)).seq (paid_start (budget g))

theorem pay_index :
    Paid F (fun i => rawIn (P i) (D i)) (fun i => Ridge.index (world (D i))) T :=
  (paid_world g v).seq ((Ridge.pay_index (fun i => (profiled _ (v i).table).sound)).mono
    (fun i => (g i).levels (v i)))

theorem pay_panel :
    Paid F (fun i => rawIn (P i) (D i)) (fun i => Slip.clear (mounted (D i) (G i))) T := by
  let r := fun i => (profiled _ (v i).table).sound
  have u := paid_world g v
  have t := (Fixed.var.snd.paid (F:=F) (fun i => rawIn (P i) (D i)) (budget g)).seq
    (paid_names (budget g) (fun i => (g i).funds (v i)))
  have a := u.seq (((Fold.pay_output r).pair ((Fold.pay_book r).seq
    (Fold.Track.pay_paths r))).mono (fun i => (g i).levels (v i)))
  exact (u.pair ((Fixed.lit 0).empty.empty.paid _ (budget g))).pair
    (a.fst.pair (a.snd.pair t))

theorem pay_codes :
    Paid F (fun i => rawIn (P i) (D i)) (fun i => codes (P i) (D i)) T :=
  paid_raw P D (budget g) (fun i => (g i).funds (v i))

theorem pay_labels :
    Paid F (fun i => rawIn (P i) (D i)) (fun i => labels (P i) (D i)) T := by
  have h := ((Fixed.var.fst.fst.paid (F:=F) _ (budget g)).pair (paid_size g v))
  exact h.seq (Fixed.var.snd.payTab (Fixed.num 0)
    (show Fixed F (fun u : (ℕ × ℕ) × ℕ => Zone.physical u.1.1 u.2) by circuit)
    _ (budget g) (fun i => ((g i).funds (v i)).width))

theorem pay_keys :
    Paid F (fun i => rawIn (P i) (D i)) (fun i => keys (P i) (D i)) T :=
  ((pay_codes g v).pair (paid_size g v)).seq (Fixed.var.snd.payTab (Fixed.num 0)
    (show Fixed F (fun u : (Codes × ℕ) × ℕ => Epoch.raw u.1.1 u.2) by circuit)
    _ (budget g) (fun i => ((g i).funds (v i)).width))

end DeskPay
end NR15.Flag.Aux.Epoch
