import NR15.Flag.PaleCut

/-! Exactly the pairs leaving at this layer are side children; the
continuing child is uniquely determined by the retained hub. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Tier.Fold NR15.Run
namespace Pale
variable [DecidableEq F] {a : Fold.Slot x} {b₀ : Level.Sound N x}
  {w : Cabinet F × Fold.Lists} {I : Ids}

variable {y : Publication F N L}
  (u : Release x A τ f pay y g T z q)
  (start : top a ≤ g) (stop : g < bot a) (here : R.hub k = hub b₀ a)
  {b : ↥(TF.Children z k)}
  (stays : z.hubs.hub b.val = R.hub k)
  {l : ↥(TF.Children z k)} (gone : l ≠ b)
  (z₀ : Layout b₀ a I)

namespace Shift

include here stop start in
theorem room : g < Level.depth x (R.hub k).val := by
  rw [here]
  exact (NR15.Tier.Fold.resident b₀ (Fold.wide (Nat.le_succ_of_le start) stop)).1

include u here stop start in
theorem unique : ∃ b : ↥(TF.Children z k), z.hubs.hub b.val = R.hub k := by
  have c : R.hub k ∈ Level.cell x g (R.hub k) := by
    rw [here]; exact Fold.resident b₀ (Fold.wide start stop.le)
  have r : R.hub k ∈ Level.cell x (g+1) (R.hub k) := by
    rw [here]; exact Fold.resident b₀ (Fold.wide (Nat.le_succ_of_le start) stop)
  obtain ⟨b,v⟩ := u.reach (room start stop here) c
  exact ⟨b,Level.separate v r⟩

include u here stop start stays gone in
theorem gate_eq : gate b₀ a (z.hubs.hub l.val) = g + 1 := by
  have t := room start stop here
  have v := u.enters t l
  have m := u.beneath t l v
  rw [here] at m
  have r := (gate_iff start stop.le).mp m
  have w : ¬ g+1 < gate b₀ a (z.hubs.hub l.val) := by
    intro e
    have q := Level.separate v ((gate_iff (Nat.le_succ_of_le start) stop).mpr e)
    have p : z.hubs.hub l.val = z.hubs.hub b.val :=
      q.trans (stays.trans here).symm
    exact gone (Subtype.ext ((z.hubs.own _).symm.trans
      ((congrArg z.hubs.ofAxis p).trans (z.hubs.own _))))
  omega

include u here stop start stays gone in
theorem current : Satellite b₀ a (z.hubs.hub l.val) := by
  have z₁ := gate_eq u start stop here stays gone
  refine ⟨mem_sdiff.mpr ⟨in_body.mpr ((gate_iff le_rfl (Fold.depth b₀ a)).mpr
    (by omega)),?_⟩,by rw [z₁]; exact u.enters (room start stop here) _⟩
  intro e
  have t := (gate_iff (Fold.depth b₀ a) le_rfl).mp (in_core.mp e)
  omega

include u here stop start stays in
theorem covered (v : Satellite b₀ a i) (e : gate b₀ a i = g + 1) :
    ∃ l : ↥(TF.Children z k), l ≠ b ∧ z.hubs.hub l.val = i := by
  have t := room start stop here
  have m : i ∈ Level.cell x g (R.hub k) := by
    rw [here]; exact (gate_iff start stop.le).mpr (by omega)
  obtain ⟨l,h⟩ := u.reach t m
  have c := v.2
  rw [e] at c
  have w := Level.separate h c
  refine ⟨l,?_,w⟩
  rintro rfl
  exact (Fold.pale v.1 v.2).1 (w.symm.trans (stays.trans here))

end Shift
end Pale
end NR15.Flag.Ordered

