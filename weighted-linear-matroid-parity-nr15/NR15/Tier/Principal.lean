import NR15.Tier.Ordinary

/-! Equivalence of a principal kernel and its zero padding. This identifies
the kernel read after elimination in O1 with the original odd principal
kernel, also when the nullity is greater than one. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Matrix Set Sum
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I]

def padded (A : Matrix I I F) (s : Set I) (v : I → F) : Prop :=
  (∀ i ∉ s, v i = 0) ∧ ∀ i ∈ s, (A *ᵥ v) i = 0

def lookup (F : Type) [Field F] (e : J → I) : (I → F) →ₗ[F] J → F where
  toFun v := v ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem principal_kernel (A : Matrix I I F) {e : J → I} (inj : Function.Injective e) :
    OnKernel (nullspace (A.submatrix e e)) (padded A (range e)) (gather F e) (lookup F e) := by
  have act (x : J → F) (j : J) :
      (A *ᵥ gather F e x) (e j) = (A.submatrix e e *ᵥ x) j :=
    dot_gather e (A (e j)) x
  constructor
  · intro x hx
    refine ⟨fun _ hn => gather_miss hn x, ?_⟩
    rintro _ ⟨j, rfl⟩
    rw [act]
    exact congrFun hx j
  · intro y hy
    ext j
    rw [← act]
    change (A *ᵥ gather F e (y ∘ e)) (e j) = _
    rw [gather_pull inj _ hy.1]
    exact hy.2 _ ⟨j,rfl⟩
  · intro x _
    ext j
    exact gather_tag inj x j
  · exact fun _ hy => gather_pull inj _ hy.1

namespace Ordinary
variable {R W K : Type} [Fintype R] [Fintype W] [Fintype K]
  [DecidableEq R] [DecidableEq W] {tag : K → R ⊕ W}

def chosen (tag : K → R ⊕ W) : Set (R ⊕ W) :=
  {j | Sum.elim (fun r => inl r ∉ range tag) (fun w => inr w ∈ range tag) j}

omit [Fintype K] [DecidableEq R] [DecidableEq W] in
theorem active_eq (A : Matrix R W F) (tag : K → R ⊕ W) :
    active A tag = padded (bipartite A) (chosen tag) := by
  funext x
  apply propext
  have act : bipartite A *ᵥ x =
      Sum.elim (A *ᵥ (x ∘ inr)) (-(Aᵀ *ᵥ (x ∘ inl))) := by
    rw [bipartite, fromBlocks_mulVec, zero_mulVec, zero_add, zero_mulVec, add_zero, neg_mulVec]
  unfold padded
  simp only [act]
  constructor
  · rintro ⟨miss, hit⟩
    constructor
    · rintro (i|w) n
      · change ¬inl i ∉ range tag at n
        obtain ⟨k, hk⟩ := not_not.mp n
        have h := hit k
        rw [hk] at h
        exact h
      · exact miss _ n
    · rintro (i|w) n
      · exact neg_eq_zero.mp (miss (inl i) n)
      · change inr w ∈ range tag at n
        obtain ⟨k, hk⟩ := n
        have h := hit k
        rw [hk] at h
        exact congrArg Neg.neg h |>.trans neg_zero
  · rintro ⟨miss, hit⟩
    constructor
    · rintro (i|w) n
      · exact congrArg Neg.neg (hit (inl i) n) |>.trans neg_zero
      · exact miss (inr w) n
    · intro k
      cases h : tag k with
      | inl i => exact miss _ (fun n => n ⟨k,h⟩)
      | inr w => exact neg_eq_zero.mp (hit (inr w) ⟨k,h⟩)

theorem legal {A : Matrix R W F} {z : R ⊕ K → F} {v : J → F} {e : J → R ⊕ W}
    (inj : Function.Injective tag) (uniq : Function.Injective e) (axes : range e = chosen tag)
    (h : Response F (nullspace (bipartite (data A tag))) z)
    (g : Response F (nullspace ((bipartite A).submatrix e e)) v) :
    ∃ t : F, t ≠ 0 ∧ project F tag z = t • gather F e v := by
  have a := project_response inj h
  rw [active_eq, ← axes] at a
  exact a.ratio ((principal_kernel _ uniq).transport g)

end Ordinary
end NR15.Tier
