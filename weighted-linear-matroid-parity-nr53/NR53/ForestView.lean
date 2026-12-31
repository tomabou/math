import NR53.AxisTree

/-! An entire exposed forest. We do not require the matrix B
to be price-feasible when opening at positive length. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

structure View (A : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n)
    (h : Fin n → Pile F) (a : Fin n → Fin n)
    (B : Matrix (Fin n) (Fin n) F) (u : Fin n → Fin n → F) : Prop where
  fixed : ∀ i, a (a i) = a i
  trees : ∀ j, a j = j → Tree A root h j {i | a i = j} u
  cross : ∀ i k, a i ≠ a k → A i k = u i ⬝ᵥ B *ᵥ u k

namespace View

theorem here (q : View A root h a B u) (i : Fin n) :
    Tree A root h (a i) {k | a k = a i} u := q.trees _ (q.fixed i)

theorem covers (q : View A root h a B u) (i k : Fin n) (z : root i = root k) : a i = a k :=
  ((q.here k).closed k rfl i z.symm : a i = a k)

theorem support (q : View A root h a B u) (i : Fin n) :
    Within {l | a l = a i} (u i) := (q.here i).local_row _ rfl

theorem seed (root : Fin n → Fin n) (h : Fin n → Pile F)
    (f : ∀ i, root (root i) = root i) (b : ∀ i, (h i).2.1 = 0)
    (z : ∀ i k, root i = root k → A i k = 0) : View A root h root A (axis F) := by
  refine ⟨f,fun j y => ?_,?_⟩
  · exact .leaf y (by simp [y]) (fun i _ => b _)
      (fun i q k e => z i k (Eq.trans q (Eq.symm e))) (fun _ _ => rfl)
  · intro i k _
    rw [axis_dot]
    exact (dot_axis _ _).symm

theorem base_eq (q : View A root h a B u) (l : ∀ i, (h i).2.1 = 0)
    (z : ∀ i k, a i = a k → B i k = 0) :
    A = B ∧ ∀ i k, a i = a k → root i = root k := by
  have y (i) : u i = axis F i ∧ ∀ k, a k = a i → root k = root i ∧ A i k = 0 := by
    cases q.here i with
    | leaf _ p _ m e =>
      exact ⟨e i rfl,fun k g => ⟨((p k).mp g).trans ((p i).mp rfl).symm,m i rfl k g⟩⟩
    | node _ _ _ t _ _ _ =>
      have := t.exists_at i rfl
      rw [l] at this
      omega
  refine ⟨?_,fun i k t => ((y k).2 i t).1⟩
  ext i k
  by_cases e : a i = a k
  · rw [z _ _ e,((y i).2 k e.symm).2]
  rw [q.cross i k e,(y i).1,(y k).1,axis_dot]
  exact dot_axis _ _

end View
end NR53.Phys
