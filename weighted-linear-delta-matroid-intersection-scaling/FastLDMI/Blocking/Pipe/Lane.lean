import FastLDMI.Blocking.Pipe.Test

/-! One operand is ordinary. The other may be a temporary
combination and then carries no late color of its own. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}


structure Lane (I K : Type) where
  l : Finset I
  x : I → K
  r : Finset I
  j : I

namespace Lane
variable {b₀ b₁ b₂ : Lane I K}

def screen (b : Lane I K) := erase b.r b.x

def Seats (b : Lane I K) := b.l ∪ b.r

def Splice (b : Lane I K) (B : I → I → K) (H : Finset I) (k : I) :=
  Split H b.screen (B b.j) k

structure Valid (T H : Finset I) (φ : I → I) (b : Lane I K) : Prop where
  left : Full T φ b.l
  right : Full T φ b.r
  apart : Disjoint b.l b.r
  early : Minimal b.r b.j
  prior : ∀ i ∈ b.l, b.j ≤ i
  low : BeforeAll H b.x b.l

def pair (B : I → I → K) (R : Finset I) (i : I) (U : Finset I) (j : I) : Lane I K :=
  if j ≤ i then ⟨R,B i,U,j⟩ else ⟨U,B j,R,i⟩

def first [DecidableEq K] (T : Finset I) (φ : I → I) (B : I → I → K)
    (b : Lane I K) (k : I) : Lane I K :=
  if B b.j k = 0 then pair B (fiber T φ k) (φ k) b.r b.j
  else ⟨∅,later (B b.j) b.screen k,fiber T φ k,φ k⟩

def second [DecidableEq K] (B : I → I → K) (b : Lane I K)
    (k : I) (U : Finset I) : Lane I K :=
  if B b.j k = 0 then ⟨b.l,b.x,U,pin U k⟩
  else ⟨b.r,B b.j,U,pin U k⟩

omit [Fintype I]

theorem Valid.full (a : Valid T H φ b₀) : Full T φ b₀.Seats :=
  a.left.union a.right

theorem Valid.mem (a : Valid T H φ b₀) : b₀.j ∈ T := a.right.1 a.early.1

theorem Valid.room (a : Valid T H φ b₀) :
    ∀ j ∈ b₀.Seats, b₀.j ≤ j :=
  fun _ z => (mem_union.mp z).elim (a.prior _) (a.early.2 _)

theorem Valid.active (g : Scheme T H φ B) (a : Valid T H φ b₀)
    (s : Splice b₀ B H k) : b₀.j ∈ H := by
  obtain ⟨i,t,v⟩ := s.nonzero.2
  exact by_contra fun y => v (g.suffix _ a.mem y _ t)

theorem Valid.fresh (g : Scheme T H φ B) (a : Valid T H φ b₀)
    (s : Splice b₀ B H k) :
    k ∈ H ∧ k ∉ b₀.Seats ∧ Disjoint (fiber T φ k) b₀.Seats := by
  have k₀ := s.last.1
  have q : k ∉ b₀.Seats := by
    intro m
    have v : b₀.screen k ≠ 0 := s.last.2.1.resolve_right fun t => t (g.upper _ _ (a.room _ m))
    have n : k ∉ b₀.r := fun t => v (if_pos t)
    have b : b₀.x k ≠ 0 := by simpa only [screen,erase,if_neg n] using v
    exact (a.low _ k₀ b _ ((mem_union.mp m).resolve_right n)).false
  exact ⟨k₀,q,a.full.fresh (g.later k₀) q⟩

end Lane

end
end FastLDMI.Blocking.Route.Pipe
