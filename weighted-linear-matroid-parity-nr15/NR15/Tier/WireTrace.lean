import NR15.Tier.WireAct

/-! A numerical witness to a board, retaining the ordinary word and
the true coordinates at each external port. Every lifted column has
zero weight on all inner tips and satisfies their linear constraints. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset

variable {F I V E : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype E] {j : I} {c : I → F} {A B C : Matrix I I F}
  {s w p : I → ℤ} {root a b : I → I} {T : Board F I E V}
  {u v : I → I → F} {R : I → V → F}

theorem compose {X Y Z : Type} [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
    [Fintype X] [DecidableEq X] {u : X → Z} {v : X → Y} {L : Y →ₗ[F] Z}
    (e : ∀ i, u i = L (v i)) (x : Ext F (X → F)) :
    Wedge.push L (Wedge.push (extend v) x) = Wedge.push (extend u) x := by
  have c : L.comp (extend v) = extend u := by
    apply (Pi.basisFun F _).ext
    intro i
    rw [Pi.basisFun_apply]
    change L (extend v (axis F i)) = extend u (axis F i)
    rw [extend_axis,extend_axis,e]
  induction x using Wedge.induction with
  | scalar r => simp
  | add x y ih jh => simp only [map_add,ih,jh]
  | left x b ih =>
    rw [map_mul,map_mul,map_mul,push_gen,push_gen,push_gen,ih]
    rw [← c,LinearMap.comp_apply]

structure Trace (T : Board F I E V) (root a : I → I) (A B : Matrix I I F)
    (u : I → I → F) (R : I → V → F) : Prop where
  inward : ∀ e i, T.names.extra e true ≠ T.port i
  ports : ∀ i, R i ∘ T.port = u i
  empty : ∀ i e, R i (T.names.extra e true) = 0
  killed : ∀ i e, (T.mat *ᵥ R i) (T.names.extra e true) = 0
  form : ∀ i k, A i k = R i ⬝ᵥ T.mat *ᵥ R k + u i ⬝ᵥ B *ᵥ u k
  near : ∀ i x, R i x ≠ 0 → a (T.anchor x) = a i
  pair : ∀ i k, R i (T.names.first k) ≠ 0 → root k = root i
  fixed : ∀ l : List I, Board.Saturated root {i | i ∈ l} →
    Wedge.push (extend (fun i => R i ∘ T.names.first)) (term F l) = term F l

namespace Trace
theorem start (A : Matrix I I F) (root a : I → I) (s p : I → ℤ) :
    Trace (Board.initial F s p) root a A A (axis F) (axis F) := by
  refine ⟨fun e => e.elim,fun _ => rfl,fun _ e => e.elim,fun _ e => e.elim,?_,?_,?_,?_⟩
  · intro i k
    change A i k = _ ⬝ᵥ (0 : Matrix I I F) *ᵥ _ + _
    rw [zero_mulVec,dotProduct_zero,zero_add,axis_dot]
    exact (dot_axis _ _).symm
  · intro i k h
    have e : k = i := by by_contra y; simp [axis,y] at h
    exact congrArg a e
  · intro i k h
    change axis F i k ≠ 0 at h
    have e : k = i := by by_contra y; simp [axis,y] at h
    exact congrArg root e
  intro l y
  clear y
  change Wedge.push (extend (axis F)) (term F l) = _
  induction l with
  | nil => exact map_one _
  | cons i l ih =>
    change Wedge.push _ (gen F (axis F i) * term F l) = _
    rw [map_mul,push_gen,extend_axis,ih]
    rfl

variable (q : Trace T root a A B u R)
include q

theorem coarsen (h : ∀ i k, a i = a k → b i = b k) :
    Trace T root b A B u R :=
  { q with near := fun i x p => h _ _ (q.near i x p) }

theorem warm {L : Matrix I I F} (e : B = C + L) :
    Trace (T.install C) root a A L u R := by
  refine ⟨q.inward,q.ports,q.empty,?_,?_,q.near,q.pair,q.fixed⟩
  · intro i h
    change ((T.mat + plug T.port C) *ᵥ R i) (T.names.extra h true) = 0
    rw [add_mulVec,Pi.add_apply,q.killed,zero_add]
    apply sum_eq_zero
    exact fun _ _ => mul_eq_zero_of_left (plug_left (q.inward h)) _
  intro i k
  change A i k = R i ⬝ᵥ (T.mat + plug T.port C) *ᵥ R k + _
  rw [q.form,e,add_mulVec,dotProduct_add,add_mulVec,dotProduct_add,plug_pairing,q.ports,q.ports,
    add_assoc]

end Trace
end NR15.Tier.Wire
