import NR15.Flag.SlotChoice

/-! Branch selection is a single scan of the physical core when
the compressed slot has no heavy pointer. -/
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
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

namespace Bottom
variable (c : Bottom r.sound a A τ f pay y T z q k)
    {b l : ↥(TF.Children z k)} {a' : Fold.Slot x}



abbrev Place (F : Type) := Fold.Panel F × ℕ
def lists (w : Place F) := Fold.Panel.lists w.1 w.2
def dir (w : Place F) := (Fold.Panel.directory w.1).1
def pivot (w : Place F) := Fold.headAt (dir w) w.2
def depth (w : Place F) := Fold.lastAt (dir w) w.2
def head (w : Place F) := (Fold.Panel.directory w.1).2.2.2 w.2
def lowerAt (w : Place F) := (Fold.Panel.directory w.1).2.2.1 w.2
def axisAt (w : Place F) := (Fold.core (lists w)).2
def owner (w : Place F) (i : ℕ) := Level.label (Fold.Panel.cabinet w.1) i (depth w+1)
def usable (w : Place F) (i : ℕ) :=
  decide (axisAt w i ≠ pivot w) && decide (axisAt w i ≠ owner w (axisAt w i))
def options (w : Place F) := NR53.enumerate (usable w) (Fold.core (lists w)).1
def first (w : Place F) := owner w (axisAt w ((options w).2 0))
def select (w : Place F) :=
  if head w = 0 then first w else Fold.headAt (dir w) (head w-1)

local notation "b₁" => (Prod.mk M (Fin.val a))

include r c

theorem pivot_at : pivot (b₁) = (R.hub k).val := by
  rw [pivot,dir,c.here]
  change Fold.headAt (Fold.Panel.directory M).1 a.val = _
  rw [r.valid.dir]; rfl

theorem depth_at : depth (b₁) = Fold.bot a := by
  rw [depth,dir]
  change Fold.lastAt (Fold.Panel.directory M).1 a.val = _
  rw [r.valid.dir]; rfl

theorem owner_at (e : z.hubs.ofAxis i = l.val) :
    owner (b₁) i.val = (z.hubs.hub l.val).val := by
  rw [owner,depth_at r c]
  change Level.label (Fold.Panel.cabinet M) i.val _ = _
  rw [r.same,Fold.thin_label]
  exact (c.opens l i e).2

theorem valid (b : ↥(TF.Children z k)) (i : Fin N) (n : ℕ)
    (y : z.hubs.ofAxis i = b.val) (o : axisAt (b₁) n = i.val) :
    usable (b₁) n = true ↔ i ≠ R.hub k ∧ i ≠ z.hubs.hub b.val := by
  simp only [usable,o,pivot_at r c,owner_at r c y,Bool.and_eq_true,decide_eq_true_eq,
    ne_eq,Fin.val_inj]

end Bottom
end NR15.Flag.Ordered

