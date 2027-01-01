import FastLDMI.Global.Finder.Propagate
import FastLDMI.Global.Finder.Small

/-! # One step through a physical positive edge with nested permissions -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
variable {P : Input V K} {L M A : Matrix V V K}
    {k : U} {h : V} {q : V → ℤ} {e : U → V} {c : V → Prop}
    {φ : V → K} {l : ℤ} {x : Bed V K}
    {z : Twig V K} {u : Record U K} {a : U → Prop} {D : Finset U}


def cutMask (g : U → G) (D : Finset U) : Arms.Allowed g := fun i d => d ⊆ cut g i D

theorem all_cut (g : U → G) (D : Finset U) :
    allOf (cutMask g D) = (· ⊆ D) := by
  funext d
  exact propext Arms.parts_subset

abbrev NamesAt (x : Bed V K) (e : U → V) := name (x.m ∘ e)
abbrev Outputs (P : Input V K) (x : Bed V K) (M : Matrix V V K) (e : U → V) :=
  P.pieces e x.q M (NamesAt x e)

section
variable (b : Branch P c h q L l φ x M) (s : Span c e) (m : e k = h)
    {heads : Heads (NamesAt x e)} (r : ∀ i, e (heads i).val = i.val)
include b s m

theorem formation :
    (Table.node (NamesAt x e) (Outputs P x M e) (x.B.submatrix e e) k (φ ∘ e)).rise k l =
      P.tile e q L := by
  rw [← b.rise s m,← b.lower s m,← b.low.weave s]
  simp only [Table.node,Table.act,fuse,Matrix.mul_assoc]

include r in
theorem meeting (t : Alt P.mat) :
    Join (NamesAt x e) (Outputs P x M e) heads (x.B.submatrix e e) k (φ ∘ e) l :=
  ⟨b.low.children s r,b.low.skew s t,b.low.allowed s,b.row s m,b.positive,by
    rw [formation b s m]; exact b.top s _ m⟩

omit m in
theorem no_inside (i j : U) (z : NamesAt x e i = NamesAt x e j) :
    (x.B.submatrix e e) i j = 0 := by
  rw [b.low.contact s]
  exact if_pos (name_eq.mp z)

omit b s m
end

def cutB (e : U → V) (x : Bed V K) :=
  tight (x.q ∘ e) (x.B.submatrix e e)
def cutF (e : U → V) (x : Bed V K) (k : U) (φ : V → K) :=
  exactRow (x.q ∘ e) k (φ ∘ e)

section
variable (b : Branch P c h q L l φ x M) (s : Span c e) (m : e k = h)
    {heads : Heads (NamesAt x e)} (r : ∀ i, e (heads i).val = i.val)
    {shelf : Shelf heads K} (t : Alt P.mat) (v : Honest P)
    (d : ∀ i, (shelf.valid i).exact (Outputs P x M e i) (cutMask (NamesAt x e) D i))
include b s m r t v d

theorem prepare :
    shelf.Preparatory k (cutB e x) (cutF e x k φ) := by
  have f := embedded t v b.face s m
  rw [← formation b s m] at f
  exact Shelf.prepare (meeting b s m r t) f (a := cutMask (NamesAt x e) D) d (no_inside b s)

theorem branch
    (a : u.Correct k shelf.slots (gram shelf.rows (cutB e x)) (shelf.rows *ᵥ cutF e x k φ)) :
    ∃ w : Board k (shelf.combine k u), w.exact (P.tile e q L) (· ⊆ D) := by
  have f := embedded t v b.face s m
  rw [← formation b s m] at f ⊢
  rw [← all_cut (NamesAt x e)]
  exact Shelf.propagate (meeting b s m r t) f d rfl rfl (no_inside b s) a

end

end
end FastLDMI.Global.Finder
