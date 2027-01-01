import FastLDMI.Arms.TJ.Cull.Parse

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

def nodes : Trail I K → ℕ
  | .last _ => 1
  | .tap _ t => t.nodes+1
  | .branch _ _ _ s t => s.nodes+t.nodes+1

def stack (j : Flags K) (b : List Bool) := {j with bits := j.bits.reverse ++ b}

def terminalSteps := steps [
    .read,.read,.read,.read,.mul,.read,.read,.jump,.write,.write,
    .read,.read,.read,.read,.mul,.read,.read,.jump,.write,.write,
    .read,.read,.read,.read,.mul,.read,.read,.jump,.write,.write,
    .read,.read,.read,.read,.mul,.read,.read,.jump,.write,.write]

def splitSteps := steps [
    .read,.read,.read,.read,.mul,.read,.read,.jump,.write,.write,
    .read,.read,.read,.read,.mul,.read,.read,.jump,.write,.write,
    .read,.read,.read,.read,.mul,.read,.read,.jump,.write,.write,
    .read,.read,.read,.read,.mul,.read,.read,.jump,.write,.write,
    .read,.read,.read,.read,.mul,.read,.read,.jump,.write,.write,
    .read,.read,.read,.read,.mul,.read,.read,.jump,.write,.write,
    .read,.read,.read,.read,.mul,.read,.read,.jump,.write,.write,
    .read,.read,.read,.read,.mul,.read,.read,.jump,.write,.write,
    .read,.read,.read,.read,.mul,.read,.read,.jump,.write,.write,
    .read,.read,.read,.read,.mul,.read,.read,.jump,.write,.write,
    .read,.read,.read,.read,.mul,.read,.read,.jump,.write,.write,
    .read,.read,.read,.read,.mul,.read,.read,.jump,.write,.write]

/-- One depth-first pass. The bits are pushed onto the same linked list,
even at a fork. Only the two scalar ratios and the live bit are read back. -/
def score (U : Finset I) : Trail I K → Plane K → List Bool → Measured (Flags K)
  | .last a,p,b => ⟨⟨p.detect a :: b,a,1,p.remain a⟩,terminalSteps⟩
  | .tap i t,p,b =>
    let j := score U t p (decide (i ∈ U) :: b)
    ⟨j.result,j.time+steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.write]⟩
  | .branch w e i s t,p,b =>
    let j := score U s (beginAt w e U i p) b
    let k := score U t (nextAt w e p j.result) j.result.bits
    let z := flip e j.result.right j.result.left * k.result.right
    ⟨⟨k.result.bits,w.left k.result.left z,w.right k.result.left z,k.result.free⟩,
      j.time+k.time+splitSteps⟩

theorem score_spec (U : Finset I) (t : Trail I K) (p : Plane K) (b : List Bool) :
    (t.score U p b).result = stack (t.prune U p) b ∧
    (t.score U p b).time ≤ 120*t.nodes := by
  induction t generalizing p b with
  | last a =>
    refine ⟨rfl,?_⟩
    change 40 ≤ 120*1
    decide
  | tap i t ih =>
    obtain ⟨g,h⟩ := ih p (decide (i ∈ U)::b)
    rw [score,nodes]
    refine ⟨?_,?_⟩
    · simp only [g,stack,prune,List.reverse_cons,List.append_assoc,List.singleton_append]
    change (score U t p (decide (i ∈ U) :: b)).time+12 ≤ _
    omega
  | branch w e i s t ih jh =>
    let a := s.score U (beginAt w e U i p) b
    let c := t.score U (nextAt w e p a.result) a.result.bits
    obtain ⟨g,h⟩ := ih (beginAt w e U i p) b
    obtain ⟨k,l⟩ := jh (nextAt w e p a.result) a.result.bits
    change c.result = _ at k
    change a.result = _ at g
    rw [score,nodes]
    refine ⟨?_,?_⟩
    · dsimp only
      unfold c a at k
      rw [k]
      unfold a at g
      simp only [g,prune,stack,done,List.reverse_append,List.append_assoc]
      rfl
    change a.time+c.time+120 ≤ _
    change a.time ≤ _ at h
    change c.time ≤ _ at l
    omega

theorem bits_length (t : Trail I K) (U : Finset I) (p : Plane K) :
    (t.prune U p).bits.length ≤ t.nodes := by
  induction t generalizing p with
  | last => exact le_rfl
  | tap i t ih => exact Nat.succ_le_succ (ih p)
  | branch w e i s t ih jh =>
    simp only [prune,done,nodes,List.length_append]
    exact le_trans (Nat.add_le_add (ih _) (jh _)) (Nat.le_succ _)

end Trail

end Cull

end
end FastLDMI.Arms.TJ
