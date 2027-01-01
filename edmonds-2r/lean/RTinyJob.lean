import RTinyJobRound
import RMove

/-!
# First-order realization of the active solver

The original network and grid remain available through the enclosing
environment. The loop state consists of one array of scalar addresses,
initially the zero vector. A single body handles all network dimensions,
all loop counters and all possible test outcomes.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed.Makes
open Uniform Uniform.ShortProbe TinyAction

private def moves : TinyMoves := @Makes.move

variable {E : Type} {γ : Env E} {I : E → Type}
    [∀ w, Ix (I w)] [∀ w, DecidableEq (I w)]
    {r : ∀ w, Network (I w)} {n q : E → ℕ}

def tinyLoop {G : E → Fin 42 → Slot} {T : ∀ w, Fin (q w) → Slot}
    {z : ∀ w, I w → Slot} (hI : Width γ I) (hn : Num γ n) (hq : Num γ q)
    (hr : N γ r) (hg : V γ G) (ht : V γ T) (hz : Reads γ (fun w => vec wire (z w))) :
    Makes γ (fun w => Job.tinyLoop (r w) (G w) (T w) (n w) (z w))
      (fun _ => opt (vec wire)) := by
  refine Makes.loop (Y := fun w _ => I w → Slot)
    (fun w k a => Job.tinyLoop (r w) (G w) (T w) k a) (fun _ _ => vec wire)
    hn z hz ?_ ?_
  · intro D δ σ s a ha
    simp only [Job.tinyLoop]
    exact Makes.pure Reads.none
  · intro D δ σ s k hk a ha
    simp only [TinyAction.loop_eq]
    refine Begin.start ?_
    refine Part.bind (tinyBody moves (hI.sub s) (hq.sub s) (hr.sub s)
      (hg.sub s) (ht.sub s) ha.vec) ?_
    intro Z ζ ρ t c hc
    refine (Part.tinyAction hc (fun j =>
      Job.tinyLoop (r (σ (ρ j))) (G (σ (ρ j))) (T (σ (ρ j))) (k (ρ j)))).congr ?_
    intro j
    cases c j <;> rfl

def tiny {G : ∀ w, Fin (q w) → Slot} (hI : Width γ I) (hN : Num γ n)
    (hq : Num γ q) (hr : N γ r) (hg : V γ G) (large : ∀ w, 42 ≤ q w) :
    Makes γ (fun w => Job.tiny (n w) (r w) (G w) (large w))
      (fun _ => opt (vec wire)) := by
  have short : V γ (fun w => G w ∘ Fin.castLE (large w)) := by
    intro D δ σ s i hi
    exact hg s (fun j => Fin.castLE (large (σ j)) (i j)) hi
  exact tinyLoop hI (hN.pow 2).succ hq hr short hg (Reads.vecZero γ I)

end SymbolicRank.Indexed.Makes
