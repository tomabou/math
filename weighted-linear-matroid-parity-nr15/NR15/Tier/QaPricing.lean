import NR15.Tier.PaBoot
import NR15.Tier.OePricing
import NR15.Tier.SrRun
import NR53.TieLabMidMoveFormer
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open NR53 NR15 NR15.Ruler Finset Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {solver : Sparse.Input F → Sparse.Stage F}
set_option maxHeartbeats 800000
open Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Postorder Postorder.Split Contacts.Remap Observed
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {u : Cursor F} {fees : Data F → ℕ → ℝ}
  {domain : Data F → Prop}

open NR53.Repair.Actual.Middle.Transit
variable {X : Type} {a : ι → X} {v : ι → Cursor F}
  {w : ι → Moves F} {g : ι → NR15.Log.Pair F}

namespace Cursor

def patchAt (u : Cursor F) (solver : Sparse.Input F → Sparse.Stage F) := hot_series solver u.1 u.2
def onward (u : Cursor F) (solver : Sparse.Input F → Sparse.Stage F) :=
  future u.width (u.patchAt solver)

theorem span_limit (h : u.Active) : (u.span:ℝ)*(u.width+1:ℝ) ≤ u.base := by
  let r := Relay.copy u.1.file u.1.runs u.2 u.span u.width
  apply le_trans _ (Data.slot_copy h.1 h.2)
  change _ ≤ Relay.price r
  unfold Relay.price
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans
    (le_add_of_nonneg_left (by positivity))

theorem onward_limit (iss : Issuer F) (h : HotSolves solver) (b : u.Active) :
    (((u.patchAt solver).2.1.1:ℝ)+1)*(u.width+1:ℝ) ≤ u.base := by
  have l := Data.slot_fee b.1 (Data.live.mp b.2).1 iss h
  apply le_trans _ l
  obtain ⟨_,_,_,_,_,_,_,_,_,p⟩ := b.1
  have e : (u.patchAt solver).1.2.1.1 = u.width :=
    (p.hot_item iss h (Data.live.mp b.2).1).width.trans p.width.symm
  change _ ≤ Splice.fee (u.patchAt solver)
  rw [Splice.fee,e]
  exact le_add_of_nonneg_left (by positivity)

end Cursor

theorem paid_shoot (iss : Issuer F) (h : HotSolves solver)
    (t : Budget T) (p : Paid F a v T) (r : Paid F a w T) (b : Paid F a g T)
    (f : Paid F a (fun i => (v i).patchAt solver) T)
    (e : ∀ i, (v i).Active) (q : ∀ i, (v i).base ≤ T i)
    (d : ∀ i, (w i).1.1 = (v i).width) :
    Paid F a (fun i => shoot (w i) solver (v i).1 (v i).2 (g i)) T := by
  have x := p.seq ((fixed_width Fixed.var.fst).paid _ t)
  have z := (x.pair f).seq ((paid_future _).mono
    (fun i => (Cursor.onward_limit iss h (e i)).trans (q i)))
  have s := p.seq ((Cursor.base_span (a₀:=v) (fun i => (e i).1)).mono q)
  have y := Reel.pay_record r p.snd b.fst s t (fun i => by
    rw [d];exact (Cursor.span_limit (e i)).trans (q i))
  have u := Reel.pay_record z ((Fixed.num 0).paid a t) b.snd f.snd.fst.fst t (fun i => by
    apply le_trans _ ((Cursor.onward_limit iss h (e i)).trans (q i))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  exact y.pair u

end NR53.Repair.Actual.Forest.Review
