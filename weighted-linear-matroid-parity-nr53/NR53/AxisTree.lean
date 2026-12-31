import NR53.PeelForm
import NR53.Embed

/-! Locality of the ordinary axes before a branch is opened. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

section

def Within (L : Set (Fin n)) (x : Fin n → F) := ∀ i, x i ≠ 0 → i ∈ L

theorem columns (x : Fin n → F) : ∑ i, x i • axis F i = x :=
  funext fun i => embed_at Function.injective_id x i

namespace Within

theorem simple (z : i ∈ L) : Within L (axis F i) := by
  intro k m
  by_cases t : k = i
  · rwa [t]
  simp [axis,t] at m

theorem widen (q : Within L x) (e : L ⊆ G) : Within G x := fun i z => e (q i z)

theorem applied (q : Within L x) (e : ∀ i ∈ L, Within G (M (axis F i))) : Within G (M x) := by
  intro k z
  by_contra h
  apply z
  rw [← columns x,map_sum,Finset.sum_apply]
  apply sum_eq_zero
  intro i _
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  by_cases y : x i = 0
  · rw [y,zero_mul]
  have t : M (axis F i) k = 0 := Classical.byContradiction fun w => h (e i (q _ y) _ w)
  rw [t,mul_zero]

theorem same (q : Within L x) (e : ∀ i ∈ L, M (axis F i) = N (axis F i)) : M x = N x := by
  rw [← columns x,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  by_cases y : x i = 0
  · rw [y,zero_smul,zero_smul]
  rw [e i (q i y)]

theorem local_eq (q : Within L x) (v : Within G y)
    (e : ∀ i ∈ L, ∀ k ∈ G, A i k = B i k) :
    x ⬝ᵥ A *ᵥ y = x ⬝ᵥ B *ᵥ y := by
  apply sum_congr rfl
  intro i _
  by_cases u : x i = 0
  · rw [u,zero_mul,zero_mul]
  congr 1
  change (∑ k, A i k * y k) = ∑ k, B i k * y k
  apply sum_congr rfl
  intro k _
  by_cases l : y k = 0
  · rw [l,mul_zero,mul_zero]
  rw [e i (q i u) k (v k l)]

theorem pairing (q : Within L x) (v : Within G y)
    (e : ∀ i ∈ L, ∀ k ∈ G, A i k = M (axis F i) ⬝ᵥ B *ᵥ M (axis F k)) :
    x ⬝ᵥ A *ᵥ y = M x ⬝ᵥ B *ᵥ M y := by
  conv_rhs => rw [← columns x,← columns y,map_sum,map_sum,sum_dotProduct]
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  rw [map_smul]
  change _ = (x i • M (axis F i)) ⬝ᵥ _
  rw [smul_dotProduct,smul_eq_mul]
  by_cases u : x i = 0
  · rw [u,zero_mul,zero_mul]
  congr 1
  rw [mulVec_sum,dotProduct_sum]
  change (∑ k, A i k * y k) = _
  apply sum_congr rfl
  intro k _
  rw [map_smul,mulVec_smul,dotProduct_smul,smul_eq_mul]
  by_cases l : y k = 0
  · rw [l,mul_zero,zero_mul]
  rw [e i (q i u) k (v k l),mul_comm]

end Within

end

/-! Recovering an original form from its actual stack records.
A leaf is one original pair. A node records the bilinear
values between its children and the map to the exposed axes. -/
section

inductive Tree (A : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n) :
    (Fin n → Pile F) → Fin n → Set (Fin n) → (Fin n → Fin n → F) → Prop where
  | leaf {h : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)} {u : Fin n → Fin n → F}
      (held : j ∈ L) (pair : ∀ i, i ∈ L ↔ root i = root j)
      (base : ∀ i ∈ L, (h i).2.1 = 0)
      (blank : ∀ i ∈ L, ∀ k ∈ L, A i k = 0)
      (entry : ∀ i ∈ L, u i = axis F i) : Tree A root h j L u
  | node {h : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)} {u v : Fin n → Fin n → F} {d : Plate F n}
      (held : j ∈ L)
      (child : ∀ i ∈ L, d.pin i ∈ centers d.pin L)
      (subset : ∀ k ∈ centers d.pin L, d.cell k ⊆ L)
      (points : d.Points h L)
      (trees : ∀ k ∈ centers d.pin L, Tree A root d.old k (d.cell k) v)
      (cross : ∀ i ∈ L, ∀ k ∈ L, d.pin i ≠ d.pin k → A i k = v i ⬝ᵥ d.K *ᵥ v k)
      (entry : ∀ i ∈ L, u i = d.lift j (v i)) : Tree A root h j L u

namespace Tree

theorem local_row (t : Tree A root h j L u) (i : Fin n) (z : i ∈ L) : Within L (u i) := by
  induction t with
  | leaf _ _ _ _ v => rw [v _ z]; exact Within.simple z
  | @node h j L u v d y a s _ _ _ g ih =>
    rw [g i z]
    have w := a i z
    have m : Within L (v i) := (ih _ w rfl).widen (s _ w)
    apply m.applied
    intro l b k e
    rw [Plate.axis_at] at e
    by_contra q
    have ne : k ≠ l := by rintro rfl; contradiction
    have f : k ≠ j := by rintro rfl; contradiction
    simp [axis,ne,f] at e

theorem closed (t : Tree A root h j L u) (i : Fin n) (z : i ∈ L) :
    ∀ k, root i = root k → k ∈ L := by
  induction t with
  | leaf _ e _ _ _ => exact fun k b => (e k).mpr (b.symm.trans ((e _).mp z))
  | node _ a s _ _ _ _ ih =>
    exact fun k b => s _ (a i z) (ih _ (a i z) rfl k b)

theorem change (t : Tree A root h j L u)
    (f : ∀ i ∈ L, (h i).2 = (h' i).2 ∨ Pile.Same (h i) (h' i))
    (g : ∀ i ∈ L, u i = v i) : Tree A root h' j L v := by
  cases t with
  | leaf y a b c d =>
    refine .leaf y a ?_ c fun i w => (g _ w).symm.trans (d i w)
    intro i w
    have q : (h i).2.1 = (h' i).2.1 := (f i w).elim (congrArg Prod.fst) Pile.Same.height
    exact q.symm.trans (b i w)
  | node y a s m b c d =>
    exact .node y a s (m.change f) b c (fun i w => (g _ w).symm.trans (d i w))

end Tree

end

end NR53.Phys
