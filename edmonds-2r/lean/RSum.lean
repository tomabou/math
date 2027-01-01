import RRec

/-! # Branching on a represented sum in a loop body -/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform
variable {E : Type} {γ : Env E} {X Y C : E → Type} {W : ∀ w, Image (C w)} {R : ∀ w, Image (X w)} {S : ∀ w, Image (Y w)}

namespace Part
variable {p : ∀ w, Job (Y w)} {B:E→Type} {next:∀w,B w→Job (Y w)} {T : ∀w,Image (B w)}

def either {v : ∀ w, X w ⊕ C w} (h : Reads γ (fun i => Indexed.either (R i) (W i) (v i)))
    (left : ∀ {Z : Type} {ζ : Env Z} {ρ : Z → E}, Pull γ ζ ρ →
      ∀ (y : ∀ j, X (ρ j)), (∀ j, v (ρ j) = Sum.inl (y j)) →
        Reads ζ (fun j => R (ρ j) (y j)) →
        Part ζ (fun j => p (ρ j)) (fun j => S (ρ j)) (fun j=>next (ρ j)) (fun j=>T (ρ j)))
    (right : ∀ {Z : Type} {ζ : Env Z} {ρ : Z → E}, Pull γ ζ ρ →
      ∀ (y : ∀ j, C (ρ j)), (∀ j, v (ρ j) = Sum.inr (y j)) →
        Reads ζ (fun j => W (ρ j) (y j)) →
        Part ζ (fun j => p (ρ j)) (fun j => S (ρ j)) (fun j=>next (ρ j)) (fun j=>T (ρ j))) :
    Part γ p S next T := by
  obtain ⟨t,ht⟩ := h
  change ∀ w, Indexed.either (R w) (W w) (v w) (t.eval (γ w)) at ht
  let L := Σ w, { x : X w // v w = .inl x }
  let U := Σ w, { y : C w // v w = .inr y }
  have low : Pull γ (fun w : L => γ w.1) Sigma.fst := ⟨.arg, fun _ => rfl⟩
  have high : Pull γ (fun w : U => γ w.1) Sigma.fst := ⟨.arg, fun _ => rfl⟩
  obtain ⟨a,ha⟩ := left low (fun w => w.2.val) (fun w => w.2.property)
    ⟨.apply .snd t .arg, fun w => by
      have e := ht w.1
      rw [w.2.property] at e
      exact e.2⟩
  obtain ⟨b,hb⟩ := right high (fun w => w.2.val) (fun w => w.2.property)
    ⟨.apply .snd t .arg, fun w => by
      have e := ht w.1
      rw [w.2.property] at e
      exact e.2⟩
  refine ⟨.branch (.apply .fst t .arg) b a,fun w => ?_⟩
  rw [Cmd.erase,Term.eval,Prim.compute]
  have e := ht w
  cases eq : v w with
  | inl x =>
    rw [eq] at e
    rw [e.1,if_neg (by decide)]
    exact ha ⟨w,⟨x,eq⟩⟩
  | inr y =>
    rw [eq] at e
    rw [e.1,if_pos rfl]
    exact hb ⟨w,⟨y,eq⟩⟩

end Part
end SymbolicRank.Indexed
