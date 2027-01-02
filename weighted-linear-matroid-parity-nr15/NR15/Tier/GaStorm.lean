import NR15.Tier.EbStorm
import NR15.Root.MdTopLevel
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Relaunch
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Root.Slice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H a b : ℕ} [NeZero n]
  {κ : Replace.Packet F} {χ : Fin n → Bool}
  {v : Mem Bool} {D : Postorder.Split.Table} {p₀ : Mem ℕ}

variable {K : Matrix (Fin n) (Fin n) F} {V : Grid F}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
  {ns Ns Hs as₀ bs : ι → ℕ} {ls : ι → Mem Bool}
  {ps : ι → Mem ℕ} {Ds : ι → Postorder.Split.Table} {ks : ι → Replace.Packet F}

open NR53.Nested NR53.Wedge.Spin.Deferred.Nested.Cut


def unroll (n N H a : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (v : Mem Bool) (V : Grid F) :=
  material n H H v κ D p₀ (tint n N H a κ D v) true V

theorem entered_unroll
    (h : Model n N H H v κ D p₀ (fun k => ¬heavy n κ v (Slice.sort N H a) k)
      (tint n N H a κ D v))
    (w : Match.Lined (Bands.colors n v) (lowTable κ v N H a K) V) :
    Match.Lined (Bands.colors n v) K (unroll n N H a κ D p₀ v V) := by
  have u := h.moved (e:=true) w
  change Match.Lined (Bands.colors n v)
    (Repair.transport (chain (Reel.step n κ) (fun k => ¬heavy n κ v (Slice.sort N H a) k) κ.1)
      (lowTable κ v N H a K)) (unroll n N H a κ D p₀ v V) at u
  rwa [lowTable,h.raw.undo] at u

set_option maxHeartbeats 750000 in
theorem paid_unroll (dt : 0 < δ)
    (ok : ∀ i, Slice.Exact (ns i) (Ns i) (Hs i) (as₀ i) (Hs i) (ks i) (Ds i) (ps i) (ls i))
    (ready : ∀ i, Slice.Bounds (ns i) (Ns i) (Hs i) (Hs i) (ls i) (ks i) (Ds i) (ps i)
      (tint (ns i) (Ns i) (Hs i) (as₀ i) (ks i) (Ds i) (ls i)))
    (V : ι → Grid F) :
    Paid F (fun i => Slice.ticket (ns i) (Ns i) (Hs i) (as₀ i) (Hs i)
      (ks i) (Ds i) (ps i) (ls i) (V i) (V i))
      (fun i => unroll (ns i) (Ns i) (Hs i) (as₀ i) (ks i) (Ds i) (ps i) (ls i) (V i))
      (fun i => Slice.price δ (Ns i) (Hs i) (Hs i)) := by
  let A := fun i => Slice.ticket (ns i) (Ns i) (Hs i) (as₀ i) (Hs i)
    (ks i) (Ds i) (ps i) (ls i) (V i) (V i)
  let T := fun i => Slice.price δ (Ns i) (Hs i) (Hs i)
  let C := fun i => Slice.tally δ (Ns i) (Hs i) (2*Hs i*Hs i)
  have e (i) := (ok i).estimate δ 0
  have s (i) : C i ≤ T i := le_add_of_nonneg_right
    (zero_le_one.trans ((ready i).costly dt.le).1)
  have d (i) : Perch.budget δ (Ns i) (Hs i) (Hs i) ≤ T i :=
    le_add_of_nonneg_left (zero_le_one.trans (e i).high.one)
  have b : Budget T := fun i => (e i).high.one.trans (s i)
  have x := Paid.input (F:=F) (a:=A) (T:=T)
  have z := x.fst.fst
  have u := x.fst.snd
  have f₀ : Fixed F (fun x : Slice.Show F × ℕ => Slice.load x.1 x.2) := by circuit
  have g := (x.pair z.snd.snd.snd.fst).seq ((f₀.paid _ b).seq (paid_tags _ Ns
      (fun i => (e i).cols) (fun i => (e i).length) (fun i _ => (ok i).boundary)
      (fun i => (e i).high.base_time.trans (s i)) (fun i => (ok i).funds.trans (s i))))
  have w (i) := ((base_nat (e i).length).trans (e i).high.base_time).trans (s i)
  have v₂ : Fixed F (fun x : ((ℕ × Mem Bool) × ℕ) => !(x.1.2 x.2)) := by circuit
  have q := (u.snd.fst.fst.pair g).seq (Fixed.left.payTab (.bit false) v₂ _ b w)
  have y := (z.fst.pair (z.snd.snd.fst.pair z.snd.snd.snd.snd)).pair
    (u.fst.pair ((u.snd.pair q).pair (((Fixed.bit (F:=F) true).paid A b).pair x.snd.snd)))
  exact y.seq ((paid_material dt ready (fun _ => true) V).mono d)

end NR15.Root.Solo.Relaunch


