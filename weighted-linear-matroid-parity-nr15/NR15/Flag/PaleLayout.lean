import NR15.Flag.PublicGrow
import NR15.Flag.MergeIds

/-! Order white satellite pairs by their physical exit depths.
The only tie break retained here is their order in the sorted array. -/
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


def Satellite (b₀ : Level.Sound N x) (a : Fold.Slot x) (i : Fin N) :=
  i ∈ Body b₀ a \ Core b₀ a ∧ i ∈ Level.cell x (gate b₀ a i) i

structure Layout (b₀ : Level.Sound N x) (a : Fold.Slot x) (I : Ids) : Prop where
  hit : ∀ r : Fin I.1, ∃ i : Fin N, Satellite b₀ a i ∧ I.2 r.val = i.val
  all : ∀ i : Fin N, Satellite b₀ a i → ∃ r : Fin I.1, I.2 r.val = i.val
  inj : ∀ r l : Fin I.1, I.2 r.val = I.2 l.val → r = l
  sorted : ∀ r l : Fin I.1, r ≤ l → ∀ i j : Fin N, I.2 r.val = i.val →
    I.2 l.val = j.val → gate b₀ a i ≤ gate b₀ a j

def columnAt (w : Cabinet F × Fold.Lists) (t : ℕ) := (fringe w.2).2 t
def eligibleAt (w : Cabinet F × Fold.Lists) (t : ℕ) :=
  let i := columnAt w t
  decide (Level.label w.1 i (exitAt w.2 i) = i)
def keep (w : Cabinet F × Fold.Lists) := NR53.enumerate (eligibleAt w) (fringe w.2).1
def exitKey (w : Cabinet F × Fold.Lists) (l : Ids) (i : ℕ) :=
  (exitAt w.2 (columnAt w (l.2 i)):ℤ)
def source (w : Cabinet F × Fold.Lists) : Merge.Source :=
  (keep w,tab 0 (keep w).1 (exitKey w (keep w)))
def result (w : Cabinet F × Fold.Lists) : Ids :=
  let l := (Merge.output (source w)).1
  (l.1,tab 0 l.1 (columnAt w ∘ l.2))

namespace Layout
variable (h₀ : w.1 = Uncut.thin x) (u : Fold.Listed b₀ a w.2)

theorem size (w : Cabinet F × Fold.Lists) : (keep w).1 ≤ (fringe w.2).1 := by
  have q := enumerate_spec (eligibleAt w) (fringe w.2).1
  have e := Fintype.card_le_of_injective
      (fun i : Fin (keep w).1 => (⟨(keep w).2 i.val,(q.valid _ i.isLt).1⟩ : Fin (fringe w.2).1))
      (fun i j v => Fin.ext (q.inject _ i.isLt _ j.isLt (congrArg Fin.val v)))
  simpa using e

include h₀ u in
theorem valid (r : ℕ) (m : r < (fringe w.2).1) :
    ∃ i : Fin N, columnAt w r = i.val ∧
      (eligibleAt w r = true ↔ Satellite b₀ a i) ∧
      exitAt w.2 i.val = gate b₀ a i := by
  obtain ⟨i,t,e⟩ := mem_image.mp (DNS.Stack.Lists.get u.fringe m)
  have y : columnAt w r = i.val := e.symm
  have z : exitAt w.2 i.val = gate b₀ a i := u.exitAt i t
  refine ⟨i,y,?_,z⟩
  unfold eligibleAt
  simp only [y,h₀,z,Fold.thin_label,decide_eq_true_eq,Satellite,t,true_and]
  exact ⟨fun r => ⟨next_depth t,r⟩,fun r => r.2⟩

end Layout
end Pale
end NR15.Flag.Ordered

