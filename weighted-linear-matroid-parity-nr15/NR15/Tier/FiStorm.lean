import NR15.Tier.FhStorm
import NR15.Flag.RatesTickets
import NR15.Tier.SyCircuit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Relaunch
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Root.Slice NR15.Root.Needles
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

open NR15.Root.Cargo NR15.Root.Pivot NR15.Root.Mid NR15.Digit NR15.Flag
open NR53.Branched.UpperFile NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Wedge.Recover
variable {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {u : NR15.Port.Data F} {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {c : Upper (Fin n)} {r ρ : Fin n → Fin n} {π τ : Fin n → ℤ}
  {s : Fin n → Bool} {Q : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {A : Form F (Fin n → F)}
  {z : Shelf F} {x : Pivot.Scroller F}

open NR53.Branched.Restart NR53.Phys.Recording
open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
open NR15.Tier.Study (span)
open NR53.Phys.Reader

variable {η : Replace.Packet F} {p₁ l w : Mem ℕ} {σ : Fin n ≃ Fin n}
    {ξ : Upper (Fin n)} {P : FamilyOut F (Fin n)}
    {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR15.Cedar

open NR53.Wedge.Spin.Deferred.Nested NR53.Wedge.Spin.Crop
variable {z₁ : Shelf F}

open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {L : NR15.Port.Book F}

open NR15.Flag.StaticCost NR15.Run NR15.Run.TierCompiler
variable {us : ι → NR15.Port.Data F} {ms : ι → ℕ}

theorem paid_sides (us : ι → NR15.Port.Data F) (h : Budget T)
    (w : ∀ i, ((us i).1.2.2.1.width:ℝ) ≤ T i) :
    Paid F us (fun i => sidesAt (us i)) T := by
  have a := Paid.input (F:=F) (a:=us) (T:=T)
  have n₀ : Fixed F (fun u : NR15.Port.Data F => u.1.2.2.1.width) := by circuit
  have k := n₀.payTab (show Fixed F (fun _ : NR15.Port.Data F => (0:F)) by circuit)
    (show Fixed F (fun x : NR15.Port.Data F × ℕ =>
      if x.1.1.2.1 x.2 = false ∧ x.1.1.1.2.1 x.2 = x.2 then (1:F) else 0) by wireStep)
      us h w
  exact a.fst.fst.pair (k.pair (a.fst.fst.snd.fst.pair a.fst.snd.fst))

abbrev Boarding (F : Type) := ℕ × ℕ × NR15.Port.Data F

theorem fixed_wagon : Fixed F (fun y : Boarding F × (ℕ × Mem ℕ × Mem ℕ) =>
    wagon y.1.1 y.1.2.1 y.1.2.2 y.2) := by
  unfold wagon rig Macro.Migrate.side
  circuit

theorem paid_ink (ns ms : ι → ℕ) (us : ι → NR15.Port.Data F) (h : Budget T)
    (w : ∀ i, (ns i:ℝ) ≤ T i) :
    Paid F (fun i => (ns i,ms i,us i)) (fun i => ink (ns i) (us i)) T := by
  have a : Fixed F (fun y : Boarding F => (y.1,y.2.2.1.2.2.1.board.2.1)) := by circuit
  exact (a.paid _ h).seq (paid_black ns _ h w)

theorem paid_convert
    (ok : ∀ i, Clearance (ns i) (ms i) (Ns i) (Hs i) (as₀ i) (us i))
    (h : Budget T) (w : ∀ i, (ns i:ℝ) ≤ T i)
    (fit : ∀ i, Macro.Migrate.cost (Ns i) (Hs i) ≤ T i) :
    Paid F (fun i => (ns i,ms i,us i)) (fun i => convertPort (ns i) (ms i) (us i)) T := by
  have a := Paid.input (F:=F) (a:=fun i => (ns i,ms i,us i)) (T:=T)
  have b := (a.pair (paid_ink ns ms us h w)).thenFixed fixed_wagon h
  have y := b.seq ((pay_forward _ Ns Hs (fun i => (ok i).fit) (fun i => (ok i).size)).mono fit)
  exact (y.snd.fst.pair (y.snd.snd.snd.snd.pair y.fst.fst)).pair a.snd.snd.snd

set_option maxHeartbeats 700000 in
theorem paid_enroll
    (ok : ∀ i, Clearance (ns i) (ms i) (Ns i) (Hs i) (as₀ i) (us i))
    (dt : 0 < δ) (bs : ι → ℕ) :
    Paid F (fun i => (ns i,ms i,Ns i,Hs i,as₀ i,bs i,us i))
      (fun i => enroll (ns i) (ms i) (Ns i) (Hs i) (as₀ i) (us i))
      (fun i => envelope δ (Ns i) (Hs i) (Hs i) (Hs i) 0) := by
  let X := fun i => (ns i,ms i,Ns i,Hs i,as₀ i,bs i,us i)
  let T₀ := fun i => envelope δ (Ns i) (Hs i) (Hs i) (Hs i) 0
  have e (i) : StaticCost.cap δ (Ns i) (Hs i) (Hs i) 0 0 ≤ T₀ i :=
    (ok i).bill.envelope_base dt
  have h : Budget T₀ := fun i => ((ok i).bill.bounds dt).one.trans (e i)
  have w (i) : (ns i:ℝ) ≤ T₀ i :=
    (Nat.cast_le.mpr (ok i).span).trans (((ok i).bill.bounds dt).width.trans (e i))
  have a := Paid.input (F:=F) (a:=X) (T:=T₀)
  have u := a.snd.snd
  have z := u.snd.snd
  have j := a.fst.pair (a.snd.fst.pair z.snd.snd)
  have v := j.seq (paid_convert ok h w (fun i => (ok i).bill.envelope_migrate dt))
  have side' := v.seq (paid_sides _ h w)
  have k := (u.fst.pair (u.snd.fst.pair (z.fst.pair (z.snd.fst.pair v)))).seq
    (paid_base (fun i => (ok i).lines) (fun i => (ok i).bill) dt bs)
  exact (j.seq (paid_ink ns ms us h w)).fst.pair (k.pair side')

end NR15.Root.Solo.Relaunch
