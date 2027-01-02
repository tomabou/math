import NR15.Flag.IvoryCoords

/-! Saturation fixes the two numerical rows of a white pair.
The order of the elementary scan is therefore transportable. -/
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

structure Mirror (d : ChildrenAt z k → Ledger F N L) (d' : ChildrenAt z' k' → Ledger F M L')
    (u : ChildrenAt z k) (same : ∀ i, Cloned σ (d i) (d' (I i))) : Prop where
  link : Replay d d' (reindex same) σ
  main : z.hubs.hub u.val = R.hub k
  main' : z'.hubs.hub (I u).val = R'.hub k'
  start : ∀ j, NR15.Flag.Ordered.TF.start d' (reindex same j) =
    NR15.Flag.Ordered.TF.start d j
  contact : ∀ i j, input d' (reindex same i) (reindex same j) = input d i j

theorem read_at (b : z.hubs.hub u.val = R.hub k) (r : Pair d u)
    (j : (d u).Slot) (t : Cells d) :
    Pale.row r j (coords d t) =
    if j = unit d u then NR15.Flag.Ordered.TF.start d t else
      input d ⟨u,j⟩ t - NR15.Flag.Ordered.TF.start d ⟨u,j⟩ * input d (hubCell d u) t := by
  rw [Pale.row]
  split
  · rfl
  next m =>
    have e : coords d (hubCell d u) = axis F (R.hub k) := congrArg (axis F) b
    rw [NR15.Flag.Ordered.TF.input,Form.table,of_apply,of_apply,NR15.Flag.Ordered.TF.start,
      Function.comp_apply,at_face u _ m,e]

variable {same} (m₀ : Mirror d d' u same)
include m₀

theorem Mirror.read (r : Pair d u) (j : (d u).Slot) (t : Cells d) :
    Pale.row (change same r) (translate (same u) j) (coords d' (reindex same t)) =
      Pale.row r j (coords d t) := by
  rw [read_at m₀.main',read_at m₀.main]
  change (if translate (same u) j = unit d' (I u) then _ else
    input d' (reindex same ⟨u,j⟩) _ -
      NR15.Flag.Ordered.TF.start d' (reindex same ⟨u,j⟩) *
        input d' (reindex same (hubCell d u)) _) = _
  rw [m₀.start,m₀.start,m₀.contact,m₀.contact]
  cases j <;> rfl

theorem Mirror.first (r : Pair d u) (j : (d u).Slot) :
    a₁ (change same r) (translate (same u) j) = a₁ r j := by
  rw [a₁,a₁,← at_left,← at_left,← match_low,m₀.read]

theorem Mirror.second (r : Pair d u) (j : (d u).Slot) :
    a₂ (change same r) (translate (same u) j) = a₂ r j := by
  rw [a₂,a₂,← at_right,← at_right,← match_high,m₀.read]

end Ivory
end NR15.Flag.Aux
