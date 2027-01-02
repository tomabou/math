import NR15.Flag.IvoryPair

/-! Both endpoints of each white dyad are actual entries of
the flattened coordinate list. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ} {b : Node M}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



namespace Ivory
open NR15.Flag.Ordered.Pale
variable [Fintype U] [Fintype U'] {I : ChildrenAt z k ≃ ChildrenAt z' k'} {u : ChildrenAt z k}
  (same : ∀ i, Cloned σ (d i) (d' (I i)))

def lft (r : Pair d u) : Cells d := hubCell d (zoneOf r)
def rgt (r : Pair d u) : Cells d := ⟨zoneOf r,Pale.pick r⟩

theorem at_left (r : Pair d u) : coords d (lft r) = lo r := rfl
theorem at_right (r : Pair d u) : coords d (rgt r) = hi r := by
  rcases r with ⟨⟨i,⟨_|j,h⟩⟩,a⟩
  · exact (h rfl).elim
  rfl

theorem at_face (i : ChildrenAt z k) (j : (d i).Slot) (h₀ : j ≠ unit d i) :
    coords d ⟨i,j⟩ = faces d i j := by
  cases j with
  | none => exact (h₀ rfl).elim
  | some j => rfl

theorem match_low (r : Pair d u) : reindex same (lft r) = lft (change same r) := rfl
theorem match_high (r : Pair d u) : reindex same (rgt r) = rgt (change same r) := rfl

variable (link : Replay d d' (reindex same) σ)
include link

theorem side_lo (r : Pair d u) : lo (change same r) = send F σ (lo r) := by
  rw [← at_left,← match_low,link.places,at_left]

theorem side_hi (r : Pair d u) : hi (change same r) = send F σ (hi r) := by
  rw [← at_right,← match_high,link.places,at_right]

theorem accept_eq (j : (d u).Slot) :
    accepts d' (I u) (translate (same u) j) ↔ accepts d u j := by
  cases j with
  | none => exact ⟨fun _ => Or.inl rfl,fun _ => Or.inl rfl⟩
  | some j =>
    have t : (d' (I u)).tint (finCongr (same u).width j) = (d u).tint j :=
      link.tone ⟨u,some j⟩
    change (some (finCongr (same u).width j) = none ∨ (d' (I u)).tint (finCongr (same u).width j) = 1) ↔
      (some j = none ∨ (d u).tint j = 1)
    rw [t]; simp

end Ivory
end NR15.Flag.Aux
