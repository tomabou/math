import NR15.Return.Sieve
import NR53.DunlinBasisRow
import NR15.Flag.LobbyPeer
import NR53.RestartSorted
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

variable {S₀ : Selection t.rows} {u : Data F}
variable [NeZero n] {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
namespace Base
variable (v : Base t X S₀ u n e c r ρ π τ s Q A₀ K)
include v

theorem masks : Masks u.2.1 X.chosen X.live := by
  rw [← v.snapshot]
  exact ⟨fun _ => Substitute.Pool.chosen_iff.symm,fun _ => Substitute.Pool.chosen_iff.symm⟩

theorem holds : Holds t.array.matrix (markedCost t.charge X.marks) X.dual X.chosen X.live ((layout e).restrict v.seats.sub)
    (Fintype.card {i : Fin n // s i = true}) u.1.1 u.2.1 u.1.2.2.1.1.1 := by
  have g : (fun i : Fin n => u.1.2.2.1.fee i.val) = π := funext v.shelf.fees
  refine ⟨v.addr.restrict _,v.masks,⟨_,s,?_,v.shelf.values,rfl⟩,?_⟩
  · exact Branched.Represents.canonical (H:=forestForm K A₀) v.scene.real v.prepared.valid.basis
  · exact g.symm ▸ v.scene.prices

theorem archive : Archived ((layout e).restrict v.seats.sub) c.full τ u.1.2.2.1.1.1 true u.1.2.2.1.old := by
  obtain ⟨l,b,h⟩ := sieve v.shelf.tape v.entire
  have g : (fun i : Fin n => u.1.2.2.1.fee i.val) = π := funext v.shelf.fees
  have a : (fun i : Fin n => u.1.2.2.1.board.2.1 i.val) = s := funext v.shelf.values.color
  refine ⟨v.scene.space.aligned,?_,?_,v.shelf.length.trans l.symm,
    ⟨Q,A₀,K,?_,?_,v.shelf.openAt,(same_board v.shelf.values).symm⟩⟩
  · exact a.symm ▸ h _ v.shelf.uniform
  · intro i m
    exact (v.scene.outside i (by exact m)).trans (v.shelf.fees i).symm
  · change Spin.Kept _ true 0 c.full (fun i => u.1.2.2.1.fee i.val)
      (τ) (signs (fun i => u.1.2.2.1.board.2.1 i.val)) Q A₀
    rw [g,a]
    exact b
  · exact a.symm ▸ v.shelf.direct

theorem twin : Twin ((layout e).restrict v.seats.sub) (shades n u.1.2.2.1.1.1) := by
  intro i
  have a := v.scene.space.aligned
  have m : ((layout e).restrict v.seats.sub).leg (i,true) ∈ c.full.zone := a.zone.symm ▸ Set.mem_range_self _
  have b := Lobby.real_color v.scene.space.pairs v.archive.uniform m
  have h := Branched.Layout.peer_leg ((layout e).restrict v.seats.sub) i true
  exact (congrArg (shades n u.1.2.2.1.1.1) h.symm).trans b

end Base

end NR15.Port
