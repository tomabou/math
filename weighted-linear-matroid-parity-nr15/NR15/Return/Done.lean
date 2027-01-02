import NR15.Return.Fetch
import NR15.Return.Fund
import NR15.Port.Monochrome
import NR15.Port.Entries
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Branched.Restitch NR53.Skew
open NR53.Postorder NR53.Postorder.Split NR53.Wedge.Spin.Crop
variable {f g : Refill.File F} {a : Fin m ↪ Fin n} {i j₀ : Fin m}
  {c : Upper (Fin n)} {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {G K : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ : Replace.Packet F}
  {Z : Set (Fin n)} {z : Shelf F}

theorem landing (p : 0 < δ) (d₀ : δ ≤ 1/2) :
    Paced F (fun w : Last F => Mid.Engine.packet w.t w.u)
      (fun w => Digit.bare (finish w.t w.u)) (fun w => Mid.budget δ 7 0 0 w.t)
      (fun w => w.t.limit 1) := by
  let R := fun w : Last F => Mid.Engine.packet w.t w.u
  let T := fun w : Last F => toll δ 7 w.t
  let L := fun w : Last F => w.t.limit 1
  have h := paid_skim p (fun w : Last F => label w.t w.u) (fun i => i.bounds.fit)
  have t := higher_reserve (Q:=L) (h.mono (U:=T) (fun i => i.bounds.payment p d₀))
    72001 (fun i => (logFactor_mono
      (i.bounds.levels.trans (Nat.le_mul_of_pos_left (span i.t) (show 0 < 200 by decide)))).trans
      (Tier.Study.scaled_lag i.t le_rfl))
  have y := ((pay_label p).paced L).seq t
  have z := ((Paid.input (F:=F) (a:=R) (T:=T)).paced L).fst.snd.snd
  exact ((z.fst.pair (z.snd.fst.pair y)).pair z.snd.snd).grow 1000000000
    (fun i => by change toll δ 7 i.t ≤ _;unfold toll;norm_num)

/-- Both ends of the middle period, with the same exponent and lag bound. -/
def entries (F : Type) [Field F] [DecidableEq F] {δ : ℝ} (p : 0 < δ) (u : δ ≤ 1/2) :
    Entries F δ where
  start := start
  finish := finish
  first := fun _ _ g => (depart g).1
  last := fun _ _ _ _ g => land g
  d := 7
  q := 1
  kickoff := kickoff p (by decide) le_rfl
  landing := landing p u
  sorted := fun _ _ g => (depart g).2
  monochrome := fun _ _ g => start_color g


end NR15.Port
