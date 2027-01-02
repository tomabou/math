import NR15.Flag.IvoryRel

/-! The two maximizing choices of the small basis scan can
be kept, with the same tie ordering. -/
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

variable {same} (m₀ : Mirror d d' u same)
include m₀


theorem stamped (j : (d u).Slot) :
    stamp d' (I u) (translate (same u) j) = stamp d u j :=
  m₀.link.ranks ⟨u,j⟩

theorem Mirror.picked {r : Pair d u} {j t : (d u).Slot}
    (a₀ : Picked (stamp d u) (accepts d u) (a₁ r) (a₂ r) j t) :
    Picked (stamp d' (I u)) (accepts d' (I u)) (a₁ (change same r)) (a₂ (change same r))
      (translate (same u) j) (translate (same u) t) := by
  constructor
  · intro l
    obtain ⟨l,rfl⟩ := (translate (same u)).surjective l
    rw [accept_eq same m₀.link,live,live,m₀.first,m₀.second,m₀.first,m₀.second,
      stamped m₀,stamped m₀]
    exact a₀.initial _
  intro l
  obtain ⟨l,rfl⟩ := (translate (same u)).surjective l
  rw [accept_eq same m₀.link,Pale.det,Pale.det,m₀.first,m₀.second,m₀.first,m₀.second,
      m₀.first,m₀.second,stamped m₀,stamped m₀]
  exact a₀.next _

theorem Mirror.twin (r : Pair d u) (j : (d u).Slot) :
    col (lo (change same r)) (hi (change same r)) (a₁ (change same r)) (a₂ (change same r))
      (translate (same u) j) =
      send F σ (col (lo r) (hi r) (a₁ r) (a₂ r) j) := by
  rw [Pale.col,Pale.col,m₀.first,m₀.second,side_lo same m₀.link,side_hi same m₀.link,
    map_sub,map_smul,map_smul]

end Ivory
end NR15.Flag.Aux
