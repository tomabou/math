import RGrowth
import RTinyJobFinish
import ULayer

/-!
# First-order realization of the two activation loops

A step reads the original network, applies the current displacement
and runs a terminal round. The loop carries one array of addresses.
The two nested loops use the same construction with different solvers.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Uniform.ShortProbe

namespace Activate
variable {I : Type} [Ix I] [DecidableEq I] {q : ℕ}

def body (r : Network I) (o : Bool) (S : Mask I) (G : Fin q → Slot)
    (lower : LocalSolver I) (z : I → Slot) : Job (Stage I) := do
  match ← Job.move r z with
  | none => return .miss
  | some (a,_) =>
    match ← Job.round a o S G lower with
    | .miss => return .miss
    | .hit v => return .hit (← Job.vadd z v)
    | .grow w => return .grow (← Job.vadd z w)

theorem loop_eq (r : Network I) (o : Bool) (S : Mask I) (G : Fin q → Slot)
    (lower : LocalSolver I) (k : ℕ) (z : I → Slot) :
    Job.activationLoop r o S G lower (k+1) z = (Job.visit >>= fun _ => do
      match ← body r o S G lower z with
      | .miss => return none
      | .hit v => return some v
      | .grow w => Job.activationLoop r o S G lower k w) := by
  rw [Job.activationLoop]
  rfl

omit [Ix I] [DecidableEq I]
theorem miss {a : Stage I} (h : toAction a = .absent) : a = .miss := by
  cases a <;> simp_all [toAction]

theorem hit {a : Stage I} {v : I → Slot} (h : toAction a = .hit v) : a = .hit v := by
  cases a <;> simp_all [toAction]

theorem grow {a : Stage I} {v : I → Slot} (h : toAction a = .shift v) : a = .grow v := by
  cases a <;> simp_all [toAction]

end Activate

variable {E : Type} {γ : Env E} {I : E → Type} [∀ w, Ix (I w)] [∀ w, DecidableEq (I w)]
    {r : ∀ w, Network (I w)} {S : ∀ w, Mask (I w)} {z : ∀ w, I w → Slot}
    {n q : E → ℕ} {G : ∀ w, Fin (q w) → Slot} {lower : ∀ w, LocalSolver (I w)}

def Makes.activationBody (hi : Width γ I) (hq : Num γ q) (hr : N γ r) (o : Bool)
    (hs : VRead γ (fun _ => bit) S) (hg : V γ G) (hl : LocalCode γ lower) (hz : V γ z) :
    Makes γ (fun w => Activate.body (r w) o (S w) (G w) (lower w) (z w))
      (fun _ => stage) := by
  unfold Activate.body
  refine (move hi hr hz).bind ?_
  intro D δ σ s a ha
  refine option ha ?_ ?_
  · intro T ε τ t e
    simp only [e]
    exact Makes.pure (Reads.absentAction ε (fun _ => vec wire))
  · intro T ε τ t y e hy
    simp only [e]
    have u := s.trans t
    refine (round (hi.sub u) (hq.sub u) hy.left o (hs.sub u) (hg.sub u) (hl.sub u)).bind ?_
    intro Z ζ ρ v b hb
    have m := u.trans v
    refine Makes.action (a := fun w => toAction (b w)) (H := fun _ => vec wire) hb ?_ ?_ ?_
    · intro L ξ π g he
      have e' j := Activate.miss (he j)
      simp only [e']
      exact Makes.pure (Reads.absentAction ξ (fun _ => vec wire))
    · intro L ξ π g c he hc
      have e' j := Activate.hit (he j)
      simp only [e']
      refine (vadd (hi.sub (m.trans g)) (hz.sub (m.trans g)) hc.vec).bind ?_
      exact fun _ _ d => Makes.pure (Reads.hitAction (H := fun _ => vec wire) d)
    · intro L ξ π g c he hc
      have e' j := Activate.grow (he j)
      simp only [e']
      refine (vadd (hi.sub (m.trans g)) (hz.sub (m.trans g)) hc.vec).bind ?_
      exact fun _ _ d => Makes.pure (Reads.shiftAction (H := fun _ => vec wire) d)

def Makes.activationLoop (hi : Width γ I) (hn : Num γ n) (hq : Num γ q)
    (hr : N γ r) (o : Bool) (hs : VRead γ (fun _ => bit) S) (hg : V γ G)
    (hl : LocalCode γ lower) (hz : Reads γ (fun w => vec wire (z w))) :
    Makes γ (fun w => Job.activationLoop (r w) o (S w) (G w) (lower w) (n w) (z w))
      (fun _ => opt (vec wire)) := by
  refine Makes.loop (Y := fun w _ => I w → Slot)
    (fun w k => Job.activationLoop (r w) o (S w) (G w) (lower w) k)
    (fun _ _ => vec wire) hn z hz ?_ ?_
  · intro D δ σ s a ha
    simp only [Job.activationLoop]
    exact Makes.pure Reads.none
  · intro D δ σ s k _ a ha
    simp only [Activate.loop_eq]
    refine Begin.start ?_
    refine Part.bind (activationBody (hi.sub s) (hq.sub s) (hr.sub s) o (hs.sub s)
      (hg.sub s) (hl.sub s) ha.vec) ?_
    intro Z ζ ρ t b hb
    refine (Part.tinyAction (a := fun w => toAction (b w)) hb (fun j =>
      Job.activationLoop (r (σ (ρ j))) o (S (σ (ρ j))) (G (σ (ρ j)))
        (lower (σ (ρ j))) (k (ρ j)))).congr ?_
    intro j
    cases b j <;> rfl

def LocalCode.layer (hi : Width γ I) (hn : Num γ n) (hq : Num γ q) (hg : V γ G)
    (o : Bool) (hl : LocalCode γ lower) :
    LocalCode γ (fun w => Job.layer (n w) (G w) o (lower w)) := by
  intro D δ σ s a T ha ht
  exact Makes.activationLoop (hi.sub s) (hn.succ.sub s) (hq.sub s) ha o ht
    (hg.sub s) (hl.sub s) (Reads.vecZero δ _)

end SymbolicRank.Indexed
