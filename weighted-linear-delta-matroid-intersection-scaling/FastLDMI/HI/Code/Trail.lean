import FastLDMI.HI.Code.Membership

/-!
# Compiling the parent climb to two lists of indices

Insertions are accumulated in lists in constant time. Membership
masks are built just once at the end of the climb.
-/
namespace FastLDMI.HI.Code
open LDMI Finset Sum

abbrev Trail (T I R K : Type) :=
  Board T I R K × V T I R × V T I R × List (V T I R) × List (V T I R)

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R] [Fintype T]

local notation "W" => V T I R
local notation "D" => Board T I R K
local notation "P" => Trail T I R K

def hop (p : P) : P ⊕ P :=
  let B := p.1
  let u := p.2.1
  let v := p.2.2.1
  let l := p.2.2.2.1
  let r := p.2.2.2.2
  if B.owner u = B.owner v then inr p
  else if B.priority u = 0 ∧ B.priority v = 0 then inr p
  else if B.priority v ≤ B.priority u then
    inl (B,B.parent (B.owner u),v,B.owner u :: l,r)
  else inl (B,u,B.parent (B.owner v),l,B.owner v :: r)

def follow (n : ℕ) (p : P) : P :=
  match repeatStep hop n p with
  | inl q => q
  | inr q => q

def pack (p : P) : W × W × Finset W × Finset W :=
  (p.2.1,p.2.2.1,p.2.2.2.1.toFinset,p.2.2.2.2.toFinset)

def packFork (q : ForkOut W) (l r : List W) :=
  (q.c,q.g,q.left ∪ l.toFinset,q.right ∪ r.toFinset)

def tally (p : P) := p.2.2.2.1.length + p.2.2.2.2.length

theorem follow_correct (n : ℕ) (B : D) (u v : W) (l r : List W) :
    pack (follow n (B,u,v,l,r)) = packFork (B.climb n u v) l r ∧
      tally (follow n (B,u,v,l,r)) ≤ n + l.length + r.length := by
  induction n generalizing u v l r with
  | zero => simp [follow,repeatStep,Board.climb,ForkOut.stop,pack,packFork,tally]
  | succ n ih =>
    by_cases same : B.owner u = B.owner v
    · simp [follow,repeatStep,Board.climb,hop,same,ForkOut.stop,pack,packFork,tally]
    by_cases stop : B.priority u = 0 ∧ B.priority v = 0
    · simp [follow,repeatStep,Board.climb,hop,same,stop,ForkOut.stop,pack,packFork,tally]
    by_cases lt : B.priority v ≤ B.priority u
    · obtain ⟨eq,le⟩ := ih (B.parent (B.owner u)) v (B.owner u :: l) r
      have e : follow (n+1) (B,u,v,l,r) =
          follow n (B,B.parent (B.owner u),v,B.owner u :: l,r) := by
        simp [follow,repeatStep,hop,same,stop,lt]
      rw [e,eq]
      simp only [List.length_cons] at le
      refine ⟨?_,by omega⟩
      simp [Board.climb,same,stop,lt,packFork,ForkOut.addL]
    obtain ⟨eq,le⟩ := ih u (B.parent (B.owner v)) l (B.owner v :: r)
    have e : follow (n+1) (B,u,v,l,r) =
        follow n (B,u,B.parent (B.owner v),l,B.owner v :: r) := by
      simp [follow,repeatStep,hop,same,stop,lt]
    rw [e,eq]
    simp only [List.length_cons] at le
    refine ⟨?_,by omega⟩
    simp [Board.climb,same,stop,lt,packFork,ForkOut.addR]

end FastLDMI.HI.Code
