import RArrays

/-! # Constant-depth views of the input coefficient sheets -/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform
variable {E D : Type} {γ : Env E} {δ : Env D} {σ : D → E}
    {I J K : E → Type} [∀ w, Ix (I w)] [∀ w, Ix (J w)] [∀ w, Ix (K w)]

def Sheets (γ : Env E) {I J K : E → Type} [∀ w, Ix (I w)] [∀ w, Ix (J w)] [∀ w, Ix (K w)]
    (B : ∀ w, I w → Matrix (J w) (K w) Slot) :=
  ∀ ⦃D : Type⦄ ⦃δ : Env D⦄ ⦃σ : D → E⦄, Pull γ δ σ →
    ∀ (i : ∀ w, I (σ w)) (j : ∀ w, J (σ w)) (k : ∀ w, K (σ w)),
      Index δ i → Index δ j → Index δ k → Wire δ (fun w => B (σ w) (i w) (j w) (k w))

variable {B : ∀ w, I w → Matrix (J w) (K w) Slot}

def Sheets.sub (hb : Sheets γ B) (s : Pull γ δ σ) :
    Sheets δ (fun i => B (σ i)) := fun {_ _ _} t => hb (s.trans t)

def Sheets.sheet {i : ∀ w, I w} (hb : Sheets γ B) (hi : Index γ i) :
    M γ (fun w => B w (i w)) :=
  fun {_ _ _} s j k => hb s _ j k (hi.sub s)

end SymbolicRank.Indexed
