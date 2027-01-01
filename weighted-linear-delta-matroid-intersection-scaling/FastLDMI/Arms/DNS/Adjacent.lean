import FastLDMI.Arms.DNS.Expense
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Replacing two adjacent stack blocks by their union -/

variable {G : Gauge V} {P Q : Pin V} {l r : List V}
    {p q : Option V} {T : Seg V}
variable {D : Operations V} {xs : List V} {r₀ : Pulse V}
variable {C F : Cells V} {w : List V} {E : V → Status V}
variable {A A' : Search V} {v : Status V}
namespace Search


structure Adjacent (G : Gauge V) (A : Search V) (i j y : V) (l : List V) : Prop where
  left : A.cells.leader G.space i
  right : A.cells.leader G.space j
  ne : i ≠ j
  pivot : y ∈ G.space
  key : A.cells.name y = i ∨ A.cells.name y = j
  rest : Trail G A.cells l
  outside : ∀ z ∈ l, A.cells.name z ≠ i ∧ A.cells.name z ≠ j ∧ G.forces z y
  same : ∀ z, z ≠ i → z ≠ j → (touches A.cells A.path z ↔ touches A.cells l z)

theorem Ok.adjacent (g : A.Ok h B G xs k) (a : A.path = x :: y :: l) :
    Adjacent G A (A.cells.name x) (A.cells.name y) y l := by
  have t := g.trail
  rw [a] at t
  refine ⟨g.ground.lead t.head,g.ground.lead t.tail.head,
    Ne.symm (t.before List.mem_cons_self).1,t.tail.head,Or.inr rfl,t.tail.tail,?_,?_⟩
  · intro z p
    exact ⟨(t.before (List.mem_cons_of_mem _ p)).1,t.tail.before p⟩
  intro z p q
  simp [a,touches_cons,Ne.symm p,Ne.symm q]

omit [DecidableEq V] in
theorem Adjacent.symm (g : Adjacent G A i j y l) : Adjacent G A j i y l := by
  refine ⟨g.right,g.left,Ne.symm g.ne,g.pivot,g.key.symm,g.rest,?_,?_⟩
  · intro z h
    have q := g.outside z h
    exact ⟨q.2.1,q.1,q.2.2⟩
  exact fun z h w => g.same z w h

def remnant (y : V) (l : List V) (v : Status V) := if onPath v then y :: l else l

theorem Adjacent.yKey (g : Adjacent G A i j y l) (a : A.cells.Ground G.space) :
    (A.cells.join i j).name y = j := by
  rw [a.name_join i j g.pivot]
  rcases g.key with h|h <;> simp [h]

theorem Adjacent.fresh (g : Adjacent G A i j y l) (a : A.cells.Ground G.space)
    (p : z ∈ l) : (A.cells.join i j).name z = A.cells.name z := by
  rw [a.name_join i j (g.rest.member p),if_neg (g.outside _ p).1]

theorem Adjacent.trail (g : Adjacent G A i j y l) (a : A.cells.Ground G.space) (v : Status V) :
    Trail G (A.cells.join i j) (remnant y l v) := by
  have t := g.rest.stable (F := A.cells.join i j) (fun _ h => g.fresh a h)
  unfold remnant
  split
  · refine .cons g.pivot ?_ t
    intro z p
    rw [g.fresh a p,g.yKey a]
    exact (g.outside _ p).2
  exact t

theorem Adjacent.untouched (g : Adjacent G A i j y l) (a : A.cells.Ground G.space) (z : V) :
    touches (A.cells.join i j) l z ↔ touches A.cells l z := by
  constructor
  · rintro ⟨x,p,r⟩;exact ⟨x,p,(g.fresh a p).symm.trans r⟩
  rintro ⟨x,p,r⟩;exact ⟨x,p,(g.fresh a p).trans r⟩

theorem Adjacent.present (g : Adjacent G A i j y l) (a : A.cells.Ground G.space) (v : Status V) :
    onPath v = true ↔ touches (A.cells.join i j) (remnant y l v) j := by
  have z : ¬ touches A.cells l j := by rintro ⟨_,q,r⟩;exact (g.outside _ q).2.1 r
  unfold remnant
  split <;> simp_all [touches_cons,g.yKey a,g.untouched a]

theorem Adjacent.others (g : Adjacent G A i j y l) (a : A.cells.Ground G.space)
    (v : Status V) (u : z ≠ i) (w : z ≠ j) :
    touches A.cells A.path z ↔ touches (A.cells.join i j) (remnant y l v) z := by
  rw [g.same z u w]
  unfold remnant
  split <;> simp [touches_cons,g.yKey a,g.untouched a,Ne.symm w]

def rewriteSlots (E : V → Status V) (i j : V) (v : Status V) : V → Status V :=
  Function.update (Function.update E i none) j v

def fused (A : Search V) (i j y : V) (l : List V) (T : Seg V) (v : Status V) : Search V :=
  ⟨T,A.cells.join i j,rewriteSlots A.slots i j v,A.rest,remnant y l v⟩

theorem Adjacent.fused (g : Adjacent G A i j y l) (a : A.Ok h B G xs k)
    (p : Index B xs k G.space T) (b : Sound h B G (A.cells.cell i ++ A.cells.cell j) v)
    (w : v = none ∨ onPath v = true) :
    (A.fused i j y l T v).Ok h B G xs k := by
  have c := a.ground.join g.right g.ne
  refine ⟨p,c,a.members,g.trail a.ground v,?_⟩
  intro z q
  change (A.cells.join i j).leader G.space z at q
  have e : z ≠ i := by
    rintro rfl
    have y := c.own q
    rw [Cells.cell_lost _ g.ne] at y
    contradiction
  by_cases r : z = j
  · subst z
    constructor <;> simp only [Search.fused,rewriteSlots,Function.update_self,Cells.cell_join]
    · exact b
    · exact g.present a.ground v
    intro P h
    rcases w with w|w
    · rw [w] at h; contradiction
    rw [h] at w
    contradiction
  have z₀ : A.cells.leader G.space z := by
    have y := c.own q
    rw [Cells.cell_away _ e r] at y
    exact a.ground.mem.mp y
  have z' := a.guard z z₀
  constructor <;> simp only [Search.fused,rewriteSlots,Function.update_of_ne e,
    Function.update_of_ne r,Cells.cell_away _ e r]
  · exact z'.sound
  · exact z'.active.trans (g.others a.ground v e r)
  exact z'.waiting

end Search

end FastLDMI.Arms.DNS
