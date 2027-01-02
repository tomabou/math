import NR15.Tier.TnJournal
import NR53.InitLabPeriodNormalize
import NR15.Root.MdPressed
import NR15.Root.MdBallot
import NR15.Root.MdStature
import NR53.InitLabPeriodShipping

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
namespace Release

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {p s π : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F}
  {u v : Fin n → Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)} {z : Roll.Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
  {X : Set (Fin n)} {γ : Upper (Fin n)}

variable {m : Menu n}

open Branched.Rescan.Period

variable [NeZero n] {x : Cabinet F} {V : Grid F} {τ : Account n}
  {J : Matrix (Fin n) (Fin n) F}
  {H U : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {Y : H → FamilyOut F (Fin n)} {W : Set H}

open Spin.Fold Spin.Deferred.Mixed Spin.Deferred.Nested Branched
variable {r μ : Fin n → Fin n} {xs : List (Slip F (Fin n))} {ζ : Upper (Fin n)}

open Actual.Gauge Reduce.Peel
variable {R₀ : Reduce.Peel.State F} {fees : Mem ℤ} {κ : Replace.Packet F}

variable {l m₀ : ℤ}

open NR15.Tier.Track Postorder Branched.Restitch NR15.Root.Mid
variable {χ : Fin n → Bool} {q : Fin n → ℤ}
    {K₁ H₁ : Form F (Fin n → F)} {U₁ : Ext F (Fin n → F)}

open Postorder.Split Postorder.Split.Pages Postorder.Split.Pages.Compressed
open Branched.UpperFile Contacts.Remap
variable {a₀ depth₀ : ℕ} {V₀ : Grid F} {names : Mem ℕ} {virtual : Mem Bool}

open NR15.Root NR15.Root.Weave
variable {f : Fin n → Fin n}

theorem source_of_stage
    (w : StageAt τ (fun _ => (0:Fin n)) x V J M)
    (len : (Repair.printed x).1 = (n,a₀))
    (ord : Bands.Ordered n x)
    (sum : ∀ i : Fin n, Pile.Sums i.val (piles n x i)) :
    Observed.Source n a₀ x := by
  have r := rootbook w
  obtain ⟨P,u⟩ := r.shelfFamily
  have q := Middle.shown (congrArg Prod.fst len) w.typed
  refine ⟨len,live_shelves (L:=Set.univ) (T:=P) r.view r.valid
    (fun _ => Iff.rfl) (fun _ a => (a trivial).elim) q (fun _ y => u _ y.2) sum,Set.univ,?_⟩
  refine Collect.trace (T:=P) (a:=currentPin n x) (L:=Set.univ) r.valid (fun _ => Iff.rfl)
    (fun _ a => (a trivial).elim) r.fixed q (fun _ h => u _ h.2) ?_
  intro k y
  have h := ord k
  rw [y.2] at h
  have b : Hubs.side (small n x.1.1.1.1.1.2) = rowBits n a₀ := by
    have a : x.1.1.1.1.1.2 = a₀ := congrArg Prod.snd len
    ext i
    simp [Hubs.side,small,Branched.rowBits,a]
  rw [b] at h
  exact h

theorem observed_eq (x : Cabinet F) :
    Observed.stack n x = trim n (logbook x) (padAxes (leafPrice n x) 0) := by
  unfold Observed.stack Gauge.fresh
  rw [show Actual.record (Uncut.thin x) = logbook x from Splitter.strip_extract (Roll.layer x)]
  rfl

theorem Printed.shave
    (u : Printed m root X x A M γ P A₀)
    (h : Approved m root μ (leafPrice n x) (Front.paint n x.1.1) X) :
    ∃ ζ Q A₁, Shaved root μ (leafPrice n x) (evalAt n x.1.1.1.2) (Front.paint n x.1.1) γ P A₀
      (logbook x) (Observed.stack n x) ζ Q A₁ := by
  rw [observed_eq]
  exact (h.of_matches u.leaves u.zone.subset).trimmed u.kept u.count
    (Retie.sign_odd (shade n x)) (fun i => (pad_axis _ _ i).symm)

theorem padded_of_source (src : Observed.Source n a₀ x) :
    Padded n (Observed.stack n x).1 := by
  rw [observed_eq]
  exact src.padding.pack.finish _

theorem color_of (len : (Repair.printed x).1 = (n,a₀)) :
    Front.paint n x.1.1 = signs (rowBits n a₀) := by
  change signs (shade n x) = _
  rw [row_bits,len]

abbrev parcel (n d : ℕ) (x : Cabinet F) : Pages.Operand F :=
  Observed.request n d (Observed.stack n x)

abbrev sheets (n d : ℕ) (x : Cabinet F) (v : Grid F) (names : Mem ℕ) (virtual : Mem Bool) :
    Mid.Shelf F :=
  let R := Observed.stack n x
  let v' := (Reduce.Peel.output (rawBoard n d v) R.2.1).2.2
  shelfView n d v' R.1 R.2.2 names virtual

abbrev report (n d : ℕ) (x : Cabinet F) := shortOutput (parcel n d x)

abbrev actual (n : ℕ) (x : Cabinet F) :=
  rawFee n (Observed.stack n x).2.2

end Release
end NR53.Repair.Actual.Middle.Veil
