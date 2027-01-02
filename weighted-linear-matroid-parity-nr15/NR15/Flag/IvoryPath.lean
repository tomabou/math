import NR15.Flag.IvoryOld
import NR15.Flag.AuxMarks

/-! Reindexing the choice describing the two new white arms. -/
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


include same in
theorem path_at (r : Option (Pair d u)) (j : (d u).Slot) (l : ChildrenAt z k) :
    Pale.index (unit d') (I u) (r.map (change same)) (translate (same u) j) (I l) =
      translate (same l) (Pale.index (unit d) u r j l) := by
  by_cases m : l = u
  · subst l
    rw [Pale.index,Pale.index,merge_main,merge_main]
  cases r with
  | none =>
    rw [Option.map_none,twin_zero _ _ (I.injective.ne m),twin_zero _ _ m]
    rfl
  | some r =>
    rw [Option.map_some]
    by_cases t : l = zoneOf r
    · subst l
      change Pale.index (unit d') (I u) _ _ (zoneOf (change same r)) = _
      rw [twin_at,twin_at,at_pick]
    rw [twin_away (change same r) _ (I.injective.ne m) (I.injective.ne t),twin_away r _ m t]
    rfl

variable {same} (m₀ : Mirror d d' u same)
    (tiny : ∀ i : ChildrenAt z k, i ≠ u → (d i).n = 1)
    {n : ℕ} {π : ChildrenAt z k → ℕ}
    (r : Agenda d u π n)
    {tag : L → ℕ} {tag' : L' → ℕ}
    (labels : ∀ i, Agreed tag tag' (d i) (d' (I i)))

include m₀ tiny labels in
theorem marked : Agreed tag tag' r.result (refit m₀ tiny r).result := by
  change ∀ i j : Fin n, i.val = j.val → _
  intro i j e
  have h : i = j := Fin.ext e
  subst j
  change (NR15.Flag.Ordered.sum (named d') ((refit m₀ tiny r).path i)).image tag' =
    (NR15.Flag.Ordered.sum (named d) (r.path i)).image tag
  have t (l : ChildrenAt z k) :
      ((d' (I l)).issues ((refit m₀ tiny r).path i (I l))).image tag' =
        ((d l).issues (r.path i l)).image tag := by
    rw [show (refit m₀ tiny r).path i (I l) = translate (same l) (r.path i l) from
      path_at same (r.group i) (r.old i) l]
    exact (labels _).slot (same _) _
  rw [NR15.Flag.Ordered.sum,NR15.Flag.Ordered.sum,Finset.biUnion_image,Finset.biUnion_image]
  ext a
  rw [mem_biUnion,mem_biUnion]
  constructor
  · rintro ⟨l,_,b⟩
    obtain ⟨l,rfl⟩ := I.surjective l
    exact ⟨l,mem_univ _,(show a ∈ _ from (congrArg (fun s => a ∈ s) (t l)).mp b)⟩
  rintro ⟨l,_,b⟩
  exact ⟨I l,mem_univ _,(show a ∈ _ from (congrArg (fun s => a ∈ s) (t l)).mpr b)⟩

end Ivory
end NR15.Flag.Aux
