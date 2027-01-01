import RLayer
import RActive
import UScalar

/-! # One finite controller for the scalar solver, uniform in all dimensions -/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

def ScalarCode {E : Type} (γ : Env E) {I : E → Type} [∀ w, Ix (I w)]
    (solver : ∀ w, ScalarJob (I w)) :=
  ∀ ⦃D : Type⦄ ⦃δ : Env D⦄ ⦃σ : D → E⦄, Pull γ δ σ →
    ∀ (r : ∀ j, Network (I (σ j))), N δ r →
      Makes δ (fun j => solver (σ j) (r j)) (fun _ => opt (vec wire))

variable {E : Type} {γ : Env E} {I : E → Type} [∀ w, Ix (I w)]
    {solver : ∀ w, ScalarJob (I w)}

def ScalarCode.sub {D : Type} {δ : Env D} {σ : D → E}
    (hl : ScalarCode γ solver) (s : Pull γ δ σ) :
    ScalarCode δ (fun w => solver (σ w)) := fun {_ _ _} t => hl (s.trans t)

variable [∀ w, DecidableEq (I w)] {n q : E → ℕ} {G : ∀ w, Fin (q w) → Slot}

def LocalCode.active (hi : Width γ I) (hn : Num γ n) (hq : Num γ q)
    (hg : V γ G) (large : ∀ w, 42 ≤ q w) :
    LocalCode γ (I := I) (fun w => Job.active (n w) (G w) (large w)) := by
  intro D δ σ s r T hr ht
  exact Makes.active (hi.sub s) (hn.sub s) (hq.sub s) hr (hg.sub s) ht
    (fun w => large (σ w))

def ScalarCode.scalar (hi : Width γ I) (hn : Num γ n) (hq : Num γ q)
    (hg : V γ G) (large : ∀ w, 42 ≤ q w) :
    ScalarCode γ (I := I) (fun w => Job.scalar (n w) (G w) (large w)) := by
  have middle := LocalCode.layer hi hn hq hg true (LocalCode.active hi hn hq hg large)
  have outer := LocalCode.layer hi hn hq hg false middle
  intro D δ σ s r hr
  exact outer s r (fun _ _ => true) hr (fun {_ _ _} _ _ _ => Bit.const true)

end SymbolicRank.Indexed
