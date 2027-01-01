import FastLDMI.Arms.TJ.Cull.Mark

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

/-!
`Trail` is the sequence of scalar constraints of one duel, stripped
of the recovery stacks. Its variable names refer only to genuinely
new symbols. The two current symbols are explicit arguments.
-/
inductive Trail (I K : Type) where
  | last (a : K)
  | tap (i : I) (tail : Trail I K)
  | branch (w : Style K) (e : Bool) (i : I) (left right : Trail I K)

namespace Trail

def reads : Trail I K → Finset I
  | .last _ => ∅
  | .tap i t => insert i t.reads
  | .branch _ _ i s t => insert i (s.reads ∪ t.reads)

def Fresh : Trail I K → Prop
  | .last _ => True
  | .tap i t => i ∉ t.reads ∧ t.Fresh
  | .branch _ _ i s t => i ∉ s.reads ∧ i ∉ t.reads ∧ Disjoint s.reads t.reads ∧
      s.Fresh ∧ t.Fresh

structure Out (K : Type) where
  checks : List Bool
  root : K

def run (ρ : I → K) : Trail I K → K → K → Out K
  | .last a,x,y => ⟨[decide (x ≠ a*y)],y⟩
  | .tap i t,x,y =>
    let p := run ρ t x y
    ⟨decide (ρ i ≠ 0) :: p.checks,p.root⟩
  | .branch w e i s t,x,y =>
    let d := w.give x y
    let u := ρ i
    let q := run ρ s (flip e u d) (flip e d u)
    let r := run ρ t (w.hold x y) q.root
    ⟨q.checks ++ r.checks,r.root⟩

variable {s t : Trail I K}

theorem congr (h : ∀ i ∈ t.reads, ρ i = η i) (x y : K) : t.run ρ x y = t.run η x y := by
  induction t generalizing x y with
  | last => rfl
  | tap i t ih =>
    simp only [reads,mem_insert] at h
    simp only [run,h i (Or.inl rfl),ih (fun _ e => h _ (.inr e))]
  | branch w e i s t ih jh =>
    simp only [reads,mem_insert,mem_union] at h
    simp only [run,h i (Or.inl rfl),ih (fun _ a => h _ (.inr (.inl a))),
      jh (fun _ a => h _ (.inr (.inr a)))]

structure Flags (K : Type) where
  bits : List Bool
  left : K
  right : K
  free : Bool

def beginAt (w : Style K) (e : Bool) (U : Finset I) (i : I) (p : Plane K) : Plane K :=
  enter e (decide (i ∈ U)) (w.act p).second

def nextAt (w : Style K) (e : Bool) (p : Plane K) (j : Flags K) :=
  (w.act p).reduce (flip e j.right j.left) j.free

def done (w : Style K) (e : Bool) (j k : Flags K) : Flags K :=
  let z := flip e j.right j.left * k.right
  ⟨j.bits ++ k.bits,w.left k.left z,w.right k.left z,k.free⟩

def prune (U : Finset I) : Trail I K → Plane K → Flags K
  | .last a,p => ⟨[p.detect a],a,1,p.remain a⟩
  | .tap i t,p =>
    let j := prune U t p
    {j with bits := decide (i ∈ U) :: j.bits}
  | .branch w e i s t,p =>
    let a := prune U s (beginAt w e U i p)
    let b := prune U t (nextAt w e p a)
    done w e a b

end Trail

end Cull

end
end FastLDMI.Arms.TJ
