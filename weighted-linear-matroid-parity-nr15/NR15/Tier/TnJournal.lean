import NR15.Tier.TmJournal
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

theorem padded_next (u : Padded n κ) : Padded n (renew n κ fees).refreshed := by
  intro o b i l
  let j := renew n κ fees
  have c : o < j.count := b
  change (j.newFlags o).2.2.2.2 i = false
  rw [Job.newFlags,tab_in _ _ c,Job.actions,tab_in _ _ c]
  exact u o b i l

abbrev shelfView (n d : ℕ) (v : Grid F) (κ : Replace.Packet F) (fees : Mem ℤ)
    (names : Mem ℕ) (virtual : Mem Bool) : Mid.Shelf F :=
  (((rawBoard n d v,fees),(renew n κ fees).refreshed),names,virtual)

structure Published (n d : ℕ) [NeZero n] (v : Grid F) (κ : Replace.Packet F) (fees : Mem ℤ)
    (names : Mem ℕ) (virtual : Mem Bool) (γ : Upper (Fin n)) (r root : Fin n → Fin n)
    (π p : Fin n → ℤ) (P : FamilyOut F (Fin n))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (K : Form F (Fin n → F)) : Prop where
  upper : Mid.Shelf.Ok (shelfView n d v κ fees names virtual)
    γ r root π p (rowBits n d) P A₀ K
  pad : Padded n (renew n κ fees).refreshed
  wide : Wide n (renew n κ fees).refreshed
  played : Played (orderTag n (renew n κ fees).refreshed) γ.zone π
  rated : Weave.Rated n (renew n κ fees).refreshed γ.zone π
  compact : Bands.Compact n (Retie.lit n d) (renew n κ fees).refreshed
  bound : Needles.Bound n (rowBits n d) (renew n κ fees).refreshed
    (shortOutput (applyIdle n d κ fees)).2.1 (shortOutput (applyIdle n d κ fees)).2.2

set_option maxHeartbeats 1000000 in
theorem publish
    (u : Wave.Ready (test n a₀ V₀ κ fees names virtual) false γ r root π p (rowBits n a₀)
      P A₀ K ∅ [])
    (away : Refill.Partners γ.zone)
    (scope : ∀ i ∉ γ.zone, r i = i) (wide : Wide n κ) (ri : Ripe γ)
    (pad : Padded n κ) {M₀ : Mem (Pile F)}
    (h : Verified n a₀ κ fees M₀ depth₀) :
    ∃ q Q A₁ K₁, Renewed root π p (rowBits n a₀) γ A₀ K κ (renew n κ fees).refreshed q Q A₁ K₁ ∧
      Published n a₀ V₀ κ fees names virtual γ r root π q Q A₁ K₁ := by
  obtain ⟨q,Q,A₁,K₁,d⟩ := update_empty (κ:=κ) (n:=n) (fees:=fees)
    u.tape u.length u.fees u.uniform u.direct u.openAt wide
  have v : Mid.Shelf.Ok (shelfView n a₀ V₀ κ fees names virtual) γ r root π q
      (rowBits n a₀) Q A₁ K₁ := by
    refine ⟨rfl,d.tape,d.length,u.uniform,d.legal,d.blank,?_,u.fees,u.names,u.virtual,
      u.fixed,u.labels,u.leaves,u.lasting,scope⟩
    rw [d.board]
    exact u.values
  refine ⟨q,Q,A₁,K₁,d,v,padded_next pad,d.wide,d.played,rated d.tape d.length d.played,
    compression v away (of_played d.played) d.wide ri,?_⟩
  exact Needles.prepared d.tape ri d.length h.sound

set_option maxHeartbeats 1000000 in
theorem Shaved.ready
    (b : Shaved root μ π p (signs (rowBits n a₀)) γ P A₀ κ R₀ ζ Q A₁)
    (w : Flip.Encodes (rawBoard n a₀ V₀) (physical (forestForm K A₀)) (rowBits n a₀))
    (y : ∀ i, rowBits n a₀ (μ i) = rowBits n a₀ i)
    (v : Legal p (signs (rowBits n a₀)) K) (blank : Blank γ.full K)
    (j : ∀ i : Fin n, names i.val = (effective γ.zone root i).val)
    (c : ∀ i : Fin n, virtual i.val = true ↔ i ∈ γ.hidden)
    (fix : ∀ i, root (root i) = root i)
    (closed : ∀ i ∈ γ.zone, ∀ k, root k = root i → k ∈ γ.zone) :
    Wave.Ready (test n a₀ (Reduce.Peel.output (rawBoard n a₀ V₀) R₀.2.1).2.2
      R₀.1 R₀.2.2 names virtual) false ζ (effective γ.zone root) root (rawFee n R₀.2.2) p
      (rowBits n a₀) Q A₁ K ∅ [] := by
  refine ⟨b.tape,b.length,b.lower.uniform,v,fun i k x => blank i k (b.change.shape.cross x),
    b.projected w y,fun i => rfl,j,?_,?_,?_,List.nodup_nil,fun _ h => False.elim (List.not_mem_nil h),
    Set.empty_subset _,effective_fixed fix,?_,b.lower.fees,b.lower.lasts⟩
  · intro i
    rw [b.change.hidden]
    exact c i
  · intro i
    exact iff_of_false (by change ¬false = true;decide) id
  · intro i
    exact iff_of_false (by change ¬false = true;decide) List.not_mem_nil
  exact effective_labels b.lower.labels b.change.zone.subset closed fix

end Release
end NR53.Repair.Actual.Middle.Veil
