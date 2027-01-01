import FastLDMI.Batched.Price

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.External
open Arbor Polar Isle Unroll Small Shear Batched Pulse Small.Code
noncomputable section
variable {V K W U : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
  {C D : Finset V} {P Q : Input V K} {h i j : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {r s : List (Event V K)}
  {t n B c k β : ℕ} {e : U → V} {φ : Finset V → Bool} {m : V → V}
  {A : Matrix V W K} {E F H : Matrix W V K} {b : Bool}
  {v : Axis V} {w : Axis W} {G : MM.Kernels} {p : Packet V W K}
  {o : W → V → Pulse K}

def Acts (C : Finset V) (E : Matrix W V K) (M : Matrix V V K) (F : Matrix W V K) :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span (inside C) e →
    F.submatrix id e = E.submatrix id e * M.submatrix e e

def Same (C : Finset V) (E F : Matrix W V K) := ∀ i, ∀ j ∈ C, E i j = F i j

theorem Same.symm (a : Same C E F) : Same C F E := fun i j k => (a i j k).symm

theorem Same.sub (a : Same C E F) (s : Span (inside C) e) :
    E.submatrix id e = F.submatrix id e :=
  Matrix.ext fun i j => a _ _ (s.mem j)

theorem Acts.comp (a : Acts C E L F) (b : Acts C F M H)
    (p : Borderless (inside C) L ∨ Borderless (inside C) M) :
    Acts C E (L*M) H := by
  intro U _ _ e s
  rw [b s,a s,Matrix.mul_assoc]
  cases p with
  | inl p => rw [p.left s]
  | inr p => rw [p.right s]

theorem local_sum {R : Type} [AddCommMonoid R] (s : Span (inside C) e) (g : V → R) :
    ∑ i, g (e i) = ∑ i ∈ C, g i := by
  apply sum_bij (fun i _ => e i) (fun _ _ => s.mem _) (fun _ _ _ _ h => s.inj h)
  · intro i a; obtain ⟨j,k⟩ := s.fill _ a; exact ⟨j,mem_univ _,k⟩
  exact fun _ _ => rfl

theorem acts (q : ∀ i, ∀ j ∈ C, F i j = ∑ t ∈ C, E i t * M t j) :
    Acts C E M F := by
  intro U _ _ e s
  ext i j
  rw [submatrix_apply,q _ _ (s.mem _),Matrix.mul_apply,← local_sum s]
  rfl

theorem multiply_in {L : Matrix V V K} (p : Borderless (inside C) L)
    (s : Span (inside C) e) (E : Matrix W V K) :
    (E*L).submatrix id e = E.submatrix id e * L.submatrix e e := by
  ext i j
  rw [submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
  exact (s.sum (fun k => E i k * L k (e j))
    (fun k n => by dsimp only; rw [show L k (e j) = 0 from by_contra fun t =>
      n ((p t).mpr (s.mem _)),mul_zero])).symm


end
end FastLDMI.External
