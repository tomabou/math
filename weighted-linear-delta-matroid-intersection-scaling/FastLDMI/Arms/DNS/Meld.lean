import FastLDMI.Arms.DNS.Adjacent
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Paid cycle contraction with a smaller-first relabeling -/

variable {G : Gauge V} {P Q : Pin V} {l r : List V}
    {p q : Option V} {T : Seg V}
variable {D : Operations V} {xs : List V} {r₀ : Pulse V}
variable {C F : Cells V} {w : List V} {E : V → Status V}
variable {A A' : Search V} {v : Status V}
namespace Search


theorem sum_rewrite (f : Status V → ℕ) (p : i ∈ s) (q : j ∈ s) (e : i ≠ j)
    (E : V → Status V) (v : Status V) :
    (∑ x ∈ s, f (rewriteSlots E i j v x))+f (E i)+f (E j) =
      (∑ x ∈ s, f (E x))+f none+f v := by
  have a := sum_edit f p E none
  have b := sum_edit f q (Function.update E i none) v
  rw [Function.update_of_ne (Ne.symm e)] at b
  unfold rewriteSlots
  omega

theorem fused_count (u : Adjacent G A i j y l)
    (a : A.slots i = some ⟨P,true⟩) (b : A.slots j = some ⟨Q,true⟩)
    (c : Fewer G P Q v) (T : Seg V) :
    (A.fused i j y l T v).count G < A.count G := by
  have e := sum_rewrite (weight G) u.left.1 u.right.1 u.ne A.slots v
  rw [a,b,show weight G none = 0 by rfl] at e
  simp only [count,fused]
  have z := c.fuel
  omega

theorem fused_price (u : Adjacent G A i j y l)
    (a : A.slots i = some ⟨P,true⟩) (b : A.slots j = some ⟨Q,true⟩)
    (c : Fewer G P Q v) :
    (∑ x ∈ G.space,price G (rewriteSlots A.slots i j v x))+G.cost+500 ≤
       ∑ x ∈ G.space,price G (A.slots x) := by
  have e := sum_rewrite (price G) u.left.1 u.right.1 u.ne A.slots v
  rw [a,b,show price G none = 0 by rfl] at e
  have z := c.fees
  omega

theorem fused_time (d : Ok h B G xs k A) (u : Adjacent G A i j y l)
    (a : A.slots i = some ⟨P,true⟩) (b : A.slots j = some ⟨Q,true⟩)
    (c : Fewer G P Q v)
    (e : (A.cells.cell i).length ≤ (A.cells.cell j).length)
    (t : n+reserve xs k T ≤ reserve xs k A.root+G.cost+45+20*G.cap*(A.cells.cell i).length) :
    n+(A.cells.append i j).time+tick + (A.fused i j y l T v).charge G xs k ≤
      A.charge G xs k := by
  have g := d.ground.credit u.right u.ne e d.index.card
  have z := Nat.mul_le_mul_left (20*G.cap+12) g
  rw [mul_add,add_mul _ _ (A.cells.cell i).length] at z
  have w := fused_price u a b c
  have h := tick_le
  simp only [Cells.append_time,charge,fused]
  omega

def meld (D : Operations V) (A : Search V) (i j y : V) (l : List V) (P Q : Pin V) :
    Measured (Search V) :=
  let c := A.cells.append i j
  let z := D.combine A.root P Q
  ⟨⟨z.result.1,c.result,rewriteSlots A.slots i j z.result.2,A.rest,
    remnant y l z.result.2⟩,z.time+c.time+tick⟩

theorem Ok.meld (d : Ok h B G xs k A) (w : Supplies h B G xs k D)
    (u : Adjacent G A i j y l)
    (a : A.slots i = some ⟨P,true⟩) (b : A.slots j = some ⟨Q,true⟩)
    (c : G.coupled (A.cells.cell i) (A.cells.cell j))
    (e : (A.cells.cell i).length ≤ (A.cells.cell j).length) :
    let z := Search.meld D A i j y l P Q
    Next h B G xs k A z.result z.time := by
  have g := (d.guard i u.left).sound
  have p := (d.guard j u.right).sound
  rw [a] at g
  rw [b] at p
  have m : ∀ x ∈ A.cells.cell i ++ A.cells.cell j, x ∈ G.space := by
    intro x v
    rcases List.mem_append.mp v with t|t <;> exact (d.ground.mem.mp t).1
  obtain ⟨f,s,r,t⟩ := w.combine d.index (P := P) (Q := Q) g p c m
  exact ⟨u.fused d f s r.walk,fused_count u a b r _,fused_time d u a b r e t⟩

def contract (D : Operations V) (A : Search V) (x y : V) (l : List V) (P Q : Pin V) :
    Measured (Search V) :=
  let i := A.cells.name x
  let j := A.cells.name y
  if (A.cells.cell i).length ≤ (A.cells.cell j).length then meld D A i j y l P Q
  else meld D A j i y l Q P

theorem Ok.contract (d : Ok h B G xs k A) (w : Supplies h B G xs k D)
    (u : A.path = x :: y :: l)
    (a : A.slots (A.cells.name x) = some ⟨P,true⟩)
    (b : A.slots (A.cells.name y) = some ⟨Q,true⟩)
    (c : G.coupled (A.cells.cell (A.cells.name x)) (A.cells.cell (A.cells.name y))) :
    let z := Search.contract D A x y l P Q
    Next h B G xs k A z.result z.time := by
  have g := d.adjacent u
  simp only [Search.contract]
  split
  next p => exact d.meld w g a b c p
  next p => exact d.meld w g.symm b a c.symm (le_of_not_ge p)

end Search

end FastLDMI.Arms.DNS
