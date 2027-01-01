import RRec

/-! # Branching on a represented option in a loop body -/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform
variable {E : Type} {γ : Env E} {X Y : E → Type} {R : ∀ w, Image (X w)} {S : ∀ w, Image (Y w)}

namespace Part
variable {p : ∀ w, Job (Y w)} {B:E→Type} {next:∀w,B w→Job (Y w)} {T : ∀w,Image (B w)}

def option {v : ∀ w, Option (X w)} (h : Reads γ (fun i => opt (R i) (v i)))
    (no : ∀ {Z : Type} {ζ : Env Z} {ρ : Z → E}, Pull γ ζ ρ →
      (∀ j, v (ρ j) = none) → Part ζ (fun j => p (ρ j)) (fun j => S (ρ j)) (fun j=>next (ρ j)) (fun j=>T (ρ j)))
    (yes : ∀ {Z : Type} {ζ : Env Z} {ρ : Z → E}, Pull γ ζ ρ →
      ∀ (y : ∀ j, X (ρ j)), (∀ j, v (ρ j) = some (y j)) →
        Reads ζ (fun j => R (ρ j) (y j)) →
        Part ζ (fun j => p (ρ j)) (fun j => S (ρ j)) (fun j=>next (ρ j)) (fun j=>T (ρ j))) :
    Part γ p S next T := by
  refine ifCases _ h.isSome ?_ ?_
  · intro Z ζ ρ l e
    let y := fun j => (v (ρ j)).get (e j)
    have hy : ∀ j, v (ρ j) = some (y j) := fun _ => (Option.some_get _).symm
    refine yes l y hy ?_
    obtain ⟨t,ht⟩ := h.sub l
    exact ⟨.apply .snd t .arg,fun j => (ht j).2 _ (hy j)⟩
  · intro Z ζ ρ l e
    exact no l (fun j => by simpa using e j)

def resume {p : ∀ w, Job (Y w)} {B : E → Type} {next : ∀ w, B w → Job (Y w)}
    {T : ∀ w, Image (B w)} (y : ∀ w, B w) (h : Reads γ (fun i => T i (y i)))
    (e : ∀ w, p w = next w (y w)) : Part γ p S next T :=
  (Part.more (R := S) (next := next) (S := T) y h).congr (fun w => (e w).symm)

end Part
end SymbolicRank.Indexed
