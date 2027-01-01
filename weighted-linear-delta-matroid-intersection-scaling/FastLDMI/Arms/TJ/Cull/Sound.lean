import FastLDMI.Arms.TJ.Cull.Trail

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

variable [DecidableEq K] {p : Plane K}

namespace Trail
variable {s t : Trail I K} {r₀ r₁ : Flags K} {w : Style K}

structure Sound (U : Finset I) (p : Plane K) (t : Trail I K) (j : Flags K) : Prop where
  size : ∀ ρ x y, (t.run ρ x y).checks.length = j.bits.length
  detect : ∀ n, j.bits[n]? = some true ↔
    ∃ ρ x y, Allowed U ρ ∧ p.Has x y ∧ First (t.run ρ x y).checks n
  fail : ∀ {ρ x y}, Allowed U ρ → p.Has x y → true ∉ (t.run ρ x y).checks →
    let v := (t.run ρ x y).root
    x = j.left*v ∧ y = j.right*v ∧ Can j.free v
  fill : ∀ v, Can j.free v → p.Has (j.left*v) (j.right*v) ∧
    ∃ ρ, Allowed U ρ ∧ true ∉ (t.run ρ (j.left*v) (j.right*v)).checks ∧
      (t.run ρ (j.left*v) (j.right*v)).root = v

theorem end_ok (U : Finset I) (p : Plane K) (a : K) :
    Sound U p (.last a) ((last a).prune (I:=I) U p) := by
  rw [prune]
  refine ⟨fun _ _ _ => rfl,?_,?_,?_⟩
  · rintro (_|n)
    · simp only [List.getElem?_cons_zero,Option.some.injEq,Plane.detection,run,
        First,decide_eq_true_eq]
      exact ⟨fun ⟨x,y,h,g⟩ => ⟨_,x,y,unit_ok U K,h,g⟩,fun ⟨_,x,y,_,h,g⟩ => ⟨x,y,h,g⟩⟩
    simp [run,First]
  · intro ρ x y _ h e
    simp only [run,List.mem_singleton,eq_comm (a:=true),decide_eq_true_eq,ne_eq,
      not_not] at e
    subst x
    exact ⟨rfl,(one_mul _).symm,Plane.remainder.mpr h⟩
  intro v h
  simp only [one_mul,run]
  exact ⟨Plane.remainder.mp h,_,unit_ok U K,by simp,trivial⟩

theorem tap_ok (h : Sound U p t r₀) (k : i ∉ t.reads) :
    Sound U p (.tap i t) {r₀ with bits := decide (i ∈ U) :: r₀.bits} := by
  refine ⟨?_,?_,?_,?_⟩
  · intro ρ x y;simp only [run,List.length_cons,h.size]
  · rintro (_|n)
    · simp only [List.getElem?_cons_zero,Option.some.injEq,run,First,decide_eq_true_eq]
      constructor
      · intro v
        refine ⟨_,_,_,override (i:=i) (x:=1) (unit_ok U K) (.inl (decide_eq_true v)),p.zero,?_⟩
        rw [Function.update_self];exact one_ne_zero
      rintro ⟨ρ,_,_,b,_,n⟩
      exact Classical.byContradiction fun g => n (b i g)
    rw [List.getElem?_cons_succ,h.detect]
    constructor
    · rintro ⟨ρ,x,y,b,u,n⟩
      have r := congr (t:=t) (ρ:=Function.update ρ i 0) (η:=ρ)
        (fun a g => Function.update_of_ne (by rintro rfl;exact k g) ..) x y
      exact ⟨_,x,y,override (i:=i) b (can_zero _),u,
        by simp only [run,First,r,Function.update_self];simp [n]⟩
    rintro ⟨ρ,x,y,b,u,n⟩
    exact ⟨ρ,x,y,b,u,n.2⟩
  · exact fun u h₀ z => h.fail u h₀ (inactive_cons.mp z).2
  intro v u
  obtain ⟨q,ρ,b,l,w⟩ := h.fill _ u
  refine ⟨q,_,override (i:=i) b (can_zero _),?_⟩
  have r := congr (t:=t) (ρ:=Function.update ρ i 0) (η:=ρ)
    (fun a g => Function.update_of_ne (by rintro rfl;exact k g) ..)
  simp only [run,r,Function.update_self,w]
  simp [l]

end Trail

end Cull

end
end FastLDMI.Arms.TJ
