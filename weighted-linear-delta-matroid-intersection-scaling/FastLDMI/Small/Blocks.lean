import FastLDMI.Small.Leaves

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}
variable {S : V → Answer V K} {Z : V → Matrix V V K}

def blockMap (m : V → V) (Z : V → Matrix V V K) :=
  Matrix.of fun i j => if m i = m j then Z (m i) i j else 0

def rotate (m : V → V) (S : V → Answer V K) :=
  blockMap m fun i => (S i).rotation

def childIndex (m : V → V) (e : U → V) (k : V) :=
  fun j : Part (m ∘ e) k => e j.val

def unionQ (m : V → V) (S : V → Answer V K) (i : V) := (S (m i)).out.q i
def unionM (m : V → V) (S : V → Answer V K) (i : V) := (S (m i)).out.m i

structure Children (r : ℕ) (P Q : Input V K) (C : Finset V) (x : Store V K)
    (L : Matrix V V K) (S : V → Answer V K) (Z : V → Matrix V V K) : Prop where
  old : Forest P (inside C) x L
  raise : Raise P Q (inside C)
  known : ∀ i ∈ sons C x.m, Solved r P Q (part C x.m i) i x.q L (x.nodes i) (S i) (Z i)

theorem block_local (Z : V → Matrix V V K) (m : V → V) (e : U → V) :
    LocalTo (m ∘ e) ((blockMap m Z).submatrix e e) := by
  intro i j n; by_contra w; exact n (if_neg w)

theorem piece_block (m : V → V) (Z : V → Matrix V V K) (e : U → V) (k : V) :
    piece (m ∘ e) ((blockMap m Z).submatrix e e) k =
    (Z k).submatrix (childIndex m e k) (childIndex m e k) := by
  ext i j
  change (if (m ∘ e) i = (m ∘ e) j then Z ((m ∘ e) i) (e i) (e j) else 0) = Z k (e i) (e j)
  rw [i.property,j.property,if_pos rfl]

theorem child_span (s : Span (inside C) e) (m : V → V) (k : V) :
    Span (inside (part C m k)) (childIndex m e k) := by
  rw [part_def]; exact s.fiber m k

theorem piece_bridge (l : LocalTo (m ∘ e) (L.submatrix e e))
    (g : LocalTo (m ∘ e) (M.submatrix e e))
    (u : IsUnit (M.submatrix e e).det) (k : V) :
    piece (m ∘ e) (bridge M L e) k =
      piece (m ∘ e) (L.submatrix e e) k * (piece (m ∘ e) (M.submatrix e e) k)⁻¹ := by
  rw [g.piece_inv u,bridge]
  exact (l.border k).left (Span.subtype _) _

namespace Children
variable (w : Children r P Q C x L S Z) (s : Span (inside C) e)
include w s

theorem unit : IsUnit ((blockMap x.m Z).submatrix e e).det := by
  apply (block_local _ _ _).unit
  intro i
  rw [piece_block]
  by_cases v : ∃ k, x.m (e k) = i
  · obtain ⟨j,rfl⟩ := v
    exact (w.known _ (source w.old.toSurface (s.mem j))).forest.unit (child_span s _ _)
  rw [unit_iff]
  exact fun _ _ => funext fun i => (v ⟨_,i.property⟩).elim

theorem forward (k : V) :
    piece (x.m ∘ e) (bridge (blockMap x.m Z) L e) k =
      bridge (Z k) L (childIndex x.m e k) := by
  rw [piece_bridge (w.old.localMap s) (block_local ..) (w.unit s),piece_block]
  rfl

theorem reverse (k : V) :
    piece (x.m ∘ e) (bridge L (blockMap x.m Z) e) k =
      bridge L (Z k) (childIndex x.m e k) := by
  rw [piece_bridge (block_local ..) (w.old.localMap s) (w.old.unit s),piece_block]
  rfl

theorem bridge_eq : (rotate x.m S).submatrix e e = bridge (blockMap x.m Z) L e := by
  ext i j
  by_cases a : x.m (e i) = x.m (e j)
  · have t := (w.known _ (source w.old.toSurface (s.mem i))).rotated
      (child_span s _ _)
    rw [← w.forward s] at t
    exact (if_pos a).trans (congrFun (congrFun t ⟨i,rfl⟩) ⟨j,a.symm⟩)
  exact (if_neg a).trans (((w.old.localMap s).mul (block_local Z x.m e).inv).zero a).symm

end Children


end
end FastLDMI.Small
