import FastLDMI.Arms.RankTree

/-! # A pair of witnesses representing the whole two-probe test

This is a projective substitute for the two rows of the alternating
cofactor. We only use the kernel and ordinary scalar arithmetic.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {B : Matrix V V K} {s t : Finset V} {f g x y : V → K}

structure Twin (B : Matrix V V K) (s : Finset V) (x y : V → K) : Prop where
  left : Supp s x
  right : Supp s y
  rep : ∀ f, Signal B s f (wedge f x y)

theorem Broken.twin (b : Broken B s) : ∃ x y, Twin B s x y := by
  by_cases p : ∃ f g, KernelTest B s f g
  · obtain ⟨f,g,t⟩ := p
    obtain ⟨x,⟨mx,fx⟩,nx⟩ := b.pole f
    obtain ⟨y,⟨my,gy⟩,ny⟩ := b.pole g
    have fy : f ⬝ᵥ y ≠ 0 := fun h => ny (tested t _ my h gy)
    have gx : g ⬝ᵥ x ≠ 0 := fun h => nx (tested t _ mx fx h)
    have parts (z) (m : Null B s z) : ∃ c d : K, z = c • x + d • y := by
      let e := (g ⬝ᵥ z) / (g ⬝ᵥ x)
      let a := (f ⬝ᵥ z) / (f ⬝ᵥ y)
      refine ⟨e,a,sub_eq_zero.mp ?_⟩
      have k : Null B s (z - (e • x + a • y)) := by
        simpa only [one_smul] using
          (show Null B s (z - (1 : K) • (e • x + a • y)) from
            m.adjust (null_linear mx my _ _) 1)
      refine tested t _ k ?_ ?_
      · rw [dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_smul,fx,smul_zero,
          zero_add,smul_eq_mul,div_mul_cancel₀ _ fy,sub_self]
      rw [dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_smul,gy,smul_zero,
        add_zero,smul_eq_mul,div_mul_cancel₀ _ gx,sub_self]
    refine ⟨x,y,mx.1,my.1,fun u v => ?_⟩
    rw [b.test]
    constructor
    · intro h
      refine wedge_ne mx my ?_ h nx
      intro c d z
      have e := congrArg (f ⬝ᵥ ·) z
      have k := congrArg (g ⬝ᵥ ·) z
      dsimp only at e k
      rw [dotProduct_add,dotProduct_smul,dotProduct_smul,fx,smul_zero,add_zero,
        smul_eq_mul,dotProduct_zero] at e
      rw [dotProduct_add,dotProduct_smul,dotProduct_smul,gy,smul_zero,zero_add,
        smul_eq_mul,dotProduct_zero] at k
      exact ⟨(mul_eq_zero.mp e).resolve_right fy,(mul_eq_zero.mp k).resolve_right gx⟩
    intro n z m a d
    obtain ⟨k,j,rfl⟩ := parts _ m
    obtain ⟨rfl,rfl⟩ := wedge_injective _ _ n a d
    simp
  refine ⟨0,0,fun _ _ => rfl,fun _ _ => rfl,fun f g => ?_⟩
  have h : ¬ KernelTest B s f g := fun m => p ⟨f,g,m⟩
  simp [h,wedge]

omit [DecidableEq V] in
theorem Signal.equiv {u v : V → K} (a : Signal B s f u) (b : Signal B s f v) (r : V → K) :
    r ⬝ᵥ u ≠ 0 ↔ r ⬝ᵥ v ≠ 0 := (a r).symm.trans (b r)

omit [DecidableEq V] in
theorem wedge_right (u v x y : V → K) :
    v ⬝ᵥ wedge u x y = ((u ⬝ᵥ x) • v - (v ⬝ᵥ x) • u) ⬝ᵥ y := by
  rw [wedge_dot,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  ring

omit [DecidableEq V] in
theorem wedge_left (u v x y : V → K) :
    v ⬝ᵥ wedge u x y = ((v ⬝ᵥ y) • u - (u ⬝ᵥ y) • v) ⬝ᵥ x := by
  rw [wedge_dot,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  ring

theorem Cross.mix (a : Cross B s t f g) (p : Broken B s) (q : Broken B t)
    (m : Signal B s f x) (n : Signal B t g y) (u : V → K) :
    Signal B (s ∪ t) u (wedge u x y) := by
  intro v
  rw [a.factor p q,wedge_left,Signal.equiv (p.signal _) m,←wedge_left,
    wedge_right,Signal.equiv (q.signal _) n,←wedge_right]

end FastLDMI.Arms
