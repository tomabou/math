import NR53.LapwingOuterSwitch
import NR53.TieLabBasisMove
import NR53.DunlinRealRow
import NR53.DunlinRouteInclude

/-! The unmasked matrix of the original chart is recovered by applying the whole lower chain to the upper form. This is an equality of all entries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew NR53.Branched Phys Front
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n : ℕ} {g h : V} {i j k : Fin n} {B : Base V n} {l : List V}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C C' : Matrix (Fin n) (Fin n) F}
  {A M : Form F (Fin n → F)}
  {G E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {v T : Fin n → Fin n → F}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
open Branched.Rescan.Period Phys.Bands.Level Rescan.Period.Tables
variable {x : Cabinet F} {root : Fin n → Fin n} {s : Fin n → ℤ}
  {r d H : ℕ} {depth : V → ℕ} {γ : V → Spin.Structure (Fin n)}
  {u : V → Fin n → Fin n → F}

theorem Witness.original_table (w : Witness B x C root depth γ U)
    (a : Anchored B x r d H depth) (q : Verified x C root s)
    (z : r ≤ n) (fix : ∀ i, root (root i) = root i)
    (v : Projection.Inverse x C root r d H T)
    (r₀ : ∀ g, Confined (U g) (B.area g)) (u : l.Nodup) (e : ∀ g, g ∈ l)
    {R₀ : Matrix (Fin n) (Fin n) F} (k : B.avoids R₀)
    (c : physical M = Repair.transport R₀ (Projection.exposed C root (tables n r d H x) T)) :
    let R := chain B U (starter F B) l
    R 1 = 1 ∧ physical (forestForm M R) = Repair.transport R₀ C := by
  choose f tr p using fun g => (w g).2
  obtain ⟨o,m⟩ := full_samples r₀ (v:=B.pick f) (fun g => picked_samples (p g))
    u e (fun _ h => Base.pick_else h)
  rw [← k.unchanged C] at m
  exact ⟨o,chain_table (a.back q z v tr) m o (c.trans (a.normalized q z fix v k))⟩

theorem initial_operator (a : ∀ g, Spin (U g)) (l : List V) (B : Base V n) :
    Spin (chain B U (starter F B) l) := by
  induction l with
  | nil => exact fun x => ⟨x,fun _ => rfl⟩
  | cons g l h =>
    rw [initial_chain]
    exact (a g).chain h

/-! The identities of forms imply the exact exterior vacuum test for every parity completion at entry. -/
section
open Crop
variable {r₀ p : ℕ} {J : Selection p} {S : Selection r₀}
  {K : Mat F r₀ p} {b : Layout p S n}

theorem same_push (z : Ext F (Fin n → F)) :
    push (incl F (Function.Embedding.refl (Fin n))) z = z := by
  apply push_injective (Function.Embedding.refl (Fin n))
  rw [nested]
  rfl

theorem same_tracks (t : Tracks (Function.Embedding.refl (Fin n)) E G) : E = G := by
  apply LinearEquiv.ext
  intro x
  simpa only [same_push] using t x

end

end NR53.Wedge.Spin.Deferred.Ledger
