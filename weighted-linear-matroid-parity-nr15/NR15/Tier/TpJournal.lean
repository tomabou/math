import NR15.Tier.ToJournal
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

variable {P₂ : FamilyOut F (Fin n)}
  {A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

structure Dispatched (n d : ℕ) [NeZero n] (x : Cabinet F) (root μ : Fin n → Fin n)
    (v : Grid F) (names : Mem ℕ) (virtual : Mem Bool)
    (γ : Upper (Fin n)) (P : FamilyOut F (Fin n))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (K : Form F (Fin n → F))
    (ζ : Upper (Fin n)) (Q : FamilyOut F (Fin n))
    (A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (q : Fin n → ℤ) (P₂ : FamilyOut F (Fin n))
    (A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (K₁ : Form F (Fin n → F)) : Prop where
  license : Verified n d (Observed.stack n x).1 (Observed.stack n x).2.2
    (Uncut.thin x).2 (Roll.depth (Roll.layer x))
  shaved : Shaved root μ (leafPrice n x) (evalAt n x.1.1.1.2) (signs (rowBits n d))
    γ P A₀ (logbook x) (Observed.stack n x) ζ Q A₁
  renewed : Renewed root (actual n x) (evalAt n x.1.1.1.2) (rowBits n d) ζ A₁ K
    (Observed.stack n x).1 (report n d x).1 q P₂ A₂ K₁
  ready : Published n d (Reduce.Peel.output (rawBoard n d v) (Observed.stack n x).2.1).2.2
    (Observed.stack n x).1 (Observed.stack n x).2.2 names virtual ζ
    (effective γ.zone root) root (actual n x) q P₂ A₂ K₁

set_option maxHeartbeats 1200000 in
theorem Printed.dispatch
    (u : Printed m root X x (Uncut.change J M) M γ P A₀)
    (v : Present X x J M γ A₀ K)
    (h : Approved m root μ (leafPrice n x) (Front.paint n x.1.1) X)
    (src : Observed.Source n a₀ x)
    (board : Flip.Encodes (rawBoard n a₀ V₀) (Uncut.change J M) (rowBits n a₀))
    (y : ∀ i, rowBits n a₀ (μ i) = rowBits n a₀ i)
    (j : ∀ i : Fin n, names i.val = (effective X root i).val)
    (c : ∀ i : Fin n, virtual i.val = true ↔ i ∈ γ.hidden)
    (fix : ∀ i, root (root i) = root i)
    (closed : ∀ i ∈ X, ∀ k, root k = root i → k ∈ X)
    (away : Refill.Partners X) :
    ∃ ζ Q A₁ q P₂ A₂ K₁, Dispatched n a₀ x root μ V₀ names virtual γ P A₀ K
      ζ Q A₁ q P₂ A₂ K₁ := by
  obtain ⟨ζ,Q,A₁,t⟩ := u.shave h
  have colors := color_of (x:=x) (n:=n) (a₀:=a₀) src.size
  have e := v.legal
  rw [colors] at t e
  rw [← v.full] at board
  rw [← u.zone] at j closed away
  have d := t.ready board y e v.blank j c fix closed
  have a : Refill.Partners ζ.zone := t.change.zone.symm ▸ away
  have pad := padded_of_source src
  have w := verify d a src t.trace pad
  have scope (i) (g : i ∉ ζ.zone) : effective γ.zone root i = i :=
    ite_eq_right (by rwa [t.change.zone] at g)
  obtain ⟨q,P₂,A₂,K₁,z,b⟩ := publish d a scope t.wide t.ripe pad w
  exact ⟨ζ,Q,A₁,q,P₂,A₂,K₁,w,t,z,b⟩

namespace Dispatched
variable (arr : Dispatched n a₀ x root μ V₀ names virtual γ P A₀ K ζ Q A₁ q P₂ A₂ K₁)
include arr

theorem ok : Mid.Shelf.Ok (sheets n a₀ x V₀ names virtual) ζ
    (effective γ.zone root) root (actual n x) q (rowBits n a₀) P₂ A₂ K₁ := arr.ready.upper

theorem cost : ∑ i, q i = ∑ i, evalAt n x.1.1.1.2 i := arr.renewed.total

theorem sites (d : γ.Separate) (e : Spacious γ) : ζ.Site l α ↔ γ.Site l α :=
  sites_eq arr.shaved.change d e

theorem physical_eq :
    physical (forestForm K₁ A₂) =
      transport (axisChange μ (Observed.stack n x).2.1) (physical (forestForm K A₀)) :=
  arr.renewed.board.trans (arr.shaved.stored K)

end Dispatched

end Release
end NR53.Repair.Actual.Middle.Veil
