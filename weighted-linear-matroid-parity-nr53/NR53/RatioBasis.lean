import NR53.RatioEquation
import UMP.HIWallTest

/-! Two-way evaluation on the original records transfers scalar separation to linear independence and simultaneous detection on the chosen sublist. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ratio
open Finset
variable {F X V : Type} [Field F] [DecidableEq F] {i j k n d r : ℕ}
    {U : Finset ℕ} {I : Type*} {T : I → ℝ}

variable {E : Type} [AddCommGroup E] [Module F E]
    {f : V → Line F} {v : V → E} {l : List V}

structure Dual (f : V → Line F) (v : V → E) (l : List V) : Prop where
  test : ∀ β : E →ₗ[F] F, ∃ g, ∀ x ∈ l, β (v x) = eval (f x) g
  witness : ∀ g, ∃ β : E →ₗ[F] F, ∀ x ∈ l, β (v x) = eval (f x) g

def Independent (F : Type) [Field F] [Module F E] (v : V → E) (l : List V) :=
  LinearIndependent F (fun i : Fin l.length => v (l.get i))

omit [DecidableEq F] in
theorem Dual.sub (d : Dual f v l) {r : List V} (h : r ⊆ l) : Dual f v r := by
  constructor
  · intro β
    obtain ⟨g,p⟩ := d.test β
    exact ⟨g,fun x m => p x (h m)⟩
  intro g
  obtain ⟨β,p⟩ := d.witness g
  exact ⟨β,fun x m => p x (h m)⟩

omit [DecidableEq F] in
theorem independent_cons {x : V} (i : Independent F v l) (β : E →ₗ[F] F)
    (nz : β (v x) ≠ 0) (z : ∀ y ∈ l, β (v y) = 0) :
    Independent F v (x::l) := by
  have h : v x ∉ Submodule.span F (Set.range fun j : Fin l.length => v (l.get j)) := by
    intro h
    obtain ⟨y,⟨j,rfl⟩,e⟩ := UMP.Shell.span_iff_detect.mp h β nz
    exact e (z _ (l.get_mem j))
  have e : (fun j : Fin (l.length+1) => v ((x::l).get j)) =
      Fin.cons (v x) (fun j : Fin l.length => v (l.get j)) := by
    funext j
    refine Fin.cases ?_ (fun t => ?_) j
    · rw [Fin.cons_zero];rfl
    · rw [Fin.cons_succ];rfl
  change LinearIndependent F (fun j : Fin (l.length+1) => v ((x::l).get j))
  rw [e]
  exact LinearIndependent.finCons i h

theorem independent (cap : logFactor U.card < n) (c : Covers U f l)
    (d : Dual f v l) : Independent F v (selectedList n f l) := by
  induction l with
  | nil =>
    change LinearIndependent F (fun i : Fin 0 => v (([] : List V).get i))
    exact linearIndependent_empty_type
  | cons x l ih =>
    have a := ih c.tail (d.sub (fun _ t => List.mem_cons_of_mem _ t))
    rw [next]
    split
    next h =>
      obtain ⟨g,b,nz⟩ := (keep cap c).mp h
      obtain ⟨β,u⟩ := d.witness g
      apply independent_cons a β ((u x List.mem_cons_self).trans_ne nz)
      intro y m
      have r := (sublist n f l).subset m
      exact (u y (List.mem_cons_of_mem _ r)).trans (b _ r)
    · exact a

theorem detects (cap : logFactor U.card < n) (c : Covers U f l)
    (d : Dual f v l) (β : E →ₗ[F] F) {x : V} (m : x ∈ l) (nz : β (v x) ≠ 0) :
    ∃ y ∈ selectedList n f l, β (v y) ≠ 0 := by
  obtain ⟨g,h⟩ := d.test β
  by_contra bad
  push Not at bad
  have a : ZeroOn f (selectedList n f l) g := fun y e =>
    (h _ ((sublist _ _ _).subset e)).symm.trans (bad y e)
  exact nz ((h _ m).trans (((zeros cap c g).mp a) x m))

end NR53.Ratio
