import FastLDMI.Arms.DNS.Trail
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Charging direct slot updates -/

variable {G : Gauge V} {P Q : Pin V} {l r : List V}
    {p q : Option V} {T : Seg V}
variable {D : Operations V} {xs : List V} {r₀ : Pulse V}
variable {C F : Cells V} {w : List V} {E : V → Status V}
variable {A A' : Search V} {v : Status V}
namespace Search


def count (G : Gauge V) (A : Search V) :=
  A.rest.length + ∑ i ∈ G.space, weight G (A.slots i)

def charge (G : Gauge V) (xs : List V) (k : ℕ) (A : Search V) :=
  300*A.rest.length + (∑ i ∈ G.space, price G (A.slots i)) +
    (20*G.cap+12)*A.cells.credit G.space k + reserve xs k A.root

structure Next (h : V → V) (B : Matrix V V K) (G : Gauge V) (xs : List V)
    (k : ℕ) (A A' : Search V) (m : ℕ) : Prop where
  ok : A'.Ok h B G xs k
  count : A'.count G < A.count G
  time : m+A'.charge G xs k ≤ A.charge G xs k

def edit (A : Search V) (i : V) (v : Status V) (r l : List V) : Search V :=
  ⟨A.root,A.cells,Function.update A.slots i v,r,l⟩

theorem sum_edit (f : Status V → ℕ) (p : i ∈ s) (E : V → Status V) (v : Status V) :
    (∑ x ∈ s, f (Function.update E i v x))+f (E i) =
      (∑ x ∈ s, f (E x))+f v := by
  rw [← add_sum_erase _ _ p,← add_sum_erase _ (fun x => f (E x)) p,Function.update_self]
  have h : (∑ x ∈ s.erase i, f (Function.update E i v x)) = ∑ x ∈ s.erase i, f (E x) := by
    exact sum_congr rfl (fun j z => by rw [Function.update_of_ne (mem_erase.mp z).1])
  rw [h];omega

theorem Ok.edit (g : Ok h B G xs k A) (_p : A.cells.leader G.space i)
    (a : Sound h B G (A.cells.cell i) v) (b : onPath v = true ↔ touches A.cells l i)
    (c : ∀ P, v = some ⟨P,false⟩ → ∀ x ∈ A.cells.cell i, x ∈ r)
    (d : ∀ x ∈ r, x ∈ G.space)
    (f : ∀ x ∈ A.rest, A.cells.name x ≠ i → x ∈ r)
    (t : Trail G A.cells l)
    (u : ∀ j, j ≠ i → (touches A.cells l j ↔ touches A.cells A.path j)) :
    Ok h B G xs k (A.edit i v r l) := by
  refine ⟨g.index,g.ground,d,t,?_⟩
  intro j q
  by_cases y : j = i
  · subst j
    constructor <;> simp only [Search.edit,Function.update_self] <;> assumption
  have z := g.guard j q
  constructor
  · simp only [Search.edit,Function.update_of_ne y];exact z.sound
  · simp only [Search.edit,Function.update_of_ne y];exact z.active.trans (u _ y).symm
  simp only [Search.edit,Function.update_of_ne y]
  intro P a x e
  exact f x (z.waiting P a x e) (fun w => y ((g.ground.mem.mp e).2.symm.trans w))

theorem edited (w : Ok h B G xs k (A.edit i v r l))
    (p : i ∈ G.space)
    (u : r.length+weight G v < A.rest.length+weight G (A.slots i))
    (t : m+(300*r.length+price G v) ≤ 300*A.rest.length+price G (A.slots i)) :
    Next h B G xs k A (A.edit i v r l) m := by
  refine ⟨w,?_,?_⟩
  · have s := sum_edit (weight G) p A.slots v
    simp only [count,edit]
    omega
  have s := sum_edit (price G) p A.slots v
  simp only [charge,edit]
  omega

theorem replaced (w : Ok h B G xs k (A.edit i v A.rest l))
    (p : i ∈ G.space)
    (u : weight G v < weight G (A.slots i))
    (t : m+price G v ≤ price G (A.slots i)) :
    Next h B G xs k A (A.edit i v A.rest l) m :=
  edited w p (by omega) (by omega)

def tick := steps [.read,.jump,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.jump,
  .read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.jump,
  .read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.jump,
  .read,.read,.read,.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.jump,.read,.read,
  .read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
  .read,.read,.write,.write,.write,.write,.write,.write,.write,.write,.write,.write,.write,.write]

theorem tick_le : tick ≤ 100 := by decide

end Search

end FastLDMI.Arms.DNS
