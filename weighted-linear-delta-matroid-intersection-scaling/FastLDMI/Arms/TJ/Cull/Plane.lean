import FastLDMI.Arms.TJ.Cull.API

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable {x y u v a d c z : K} {e f g : Bool}

/-- Every homogeneous subspace of the two current symbols is either the
whole plane or spanned by one vector (possibly zero). -/
structure Plane (K : Type) where
  full : Bool
  fst : K
  snd : K

def Can (b : Bool) (x : K) := b = true ∨ x = 0

theorem can_zero (b : Bool) : Can b (0:K) := .inr rfl

theorem can_back (t : x ≠ 0) (h : Can g x) : g = true := h.resolve_right t

theorem can_mul (a : K) (h : Can g x) : Can g (a*x) := by
  rcases h with h|h
  · exact .inl h
  exact .inr (by rw [h,mul_zero])

namespace Plane
variable {p : Plane K}

def Has (p : Plane K) (x y : K) :=
  p.full = true ∨ ∃ t, x = p.fst * t ∧ y = p.snd * t

theorem zero (p : Plane K) : p.Has 0 0 := .inr ⟨0,by simp,by simp⟩

def prod (f g : Bool) : Plane K :=
  ⟨f && g,if f then 1 else 0,if g then 1 else 0⟩

theorem mem_prod : (prod f g).Has x y ↔ Can f x ∧ Can g y := by
  cases f <;> cases g <;> simp [prod,Has,Can]

variable [DecidableEq K]

def second (p : Plane K) : Bool := p.full || decide (p.snd ≠ 0)

def horizontal (p : Plane K) : Bool := p.full || (decide (p.snd = 0) && decide (p.fst ≠ 0))

theorem second_iff : Can p.second y ↔ ∃ x, p.Has x y := by
  simp only [Can,second,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ((h|h)|rfl)
    · exact ⟨0,.inl h⟩
    · exact ⟨_,.inr ⟨y/p.snd,rfl,(mul_div_cancel₀ y h).symm⟩⟩
    · exact ⟨0,p.zero⟩
  rintro ⟨x,h|⟨t,_,rfl⟩⟩
  · exact .inl (.inl h)
  by_cases h : p.snd = 0
  · exact .inr (by rw [h,zero_mul])
  exact .inl (.inr h)

theorem horizontal_iff : Can p.horizontal x ↔ p.Has x 0 := by
  simp only [Can,horizontal,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ((h|⟨h,b⟩)|rfl)
    · exact .inl h
    · exact .inr ⟨x/p.fst,(mul_div_cancel₀ x b).symm,by rw [h,zero_mul]⟩
    · exact p.zero
  rintro (h|⟨t,rfl,z⟩)
  · exact .inl (.inl h)
  by_cases h : p.fst*t = 0
  · exact .inr h
  exact .inl (.inr ⟨(mul_eq_zero.mp z.symm).resolve_right (right_ne_zero_of_mul h),
    left_ne_zero_of_mul h⟩)

end Plane

end Cull

end
end FastLDMI.Arms.TJ
