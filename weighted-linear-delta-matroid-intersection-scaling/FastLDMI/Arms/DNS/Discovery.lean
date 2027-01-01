import FastLDMI.Arms.DNS.Wave
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Discovering a new axis once -/

variable {l xs : List V} {mate : V → V} {adj : V → List V} {T : Seg V}
    {G : Gauge V}
variable {root : V → Bool} {F H : V → Stamp V} {v : V}
variable {N : V → List V}
variable {c d r : List (V × V)}


def enter (F : V → Stamp V) (x y : V) (n : ℕ) :=
  Function.update F y ⟨true,n,x⟩

theorem enter_seen (e : (F y).seen = false) (q : (F i).seen = true) (x : V) (n : ℕ) :
    enter F x y n i = F i := by
  have t : i ≠ y := by rintro rfl;simp [e] at q
  exact Function.update_of_ne t _ _

@[simp] theorem enter_at (F : V → Stamp V) (x y : V) (n : ℕ) :
    enter F x y n y = ⟨true,n,x⟩ := Function.update_self _ _ _

theorem Batch.enter (g : Batch h B s F m c) (e : (F y).seen = false) (x : V) (n : ℕ) :
    Batch h B s (DNS.enter F x y n) m c := by
  intro i j a
  have t := g i j a
  exact ⟨t.left,by rw [enter_seen e t.seen];exact t.seen,
    by rw [enter_seen e t.seen];exact t.depth,t.right,t.near⟩

theorem Forest.enter (g : Forest h B s root F) (t : Alt B)
    (a : AtDepth h B s F n x y) (e : (F y).seen = false) :
    Forest h B s root (DNS.enter F x y n) := by
  constructor
  · intro i p q
    have z := g.starts i p q
    rw [enter_seen e z.1]
    exact z
  intro i p q r
  by_cases y' : i = y
  · subst i
    rw [enter_at]
    exact ⟨a.left,by rw [enter_seen e a.seen];exact a.seen,
      by rw [enter_seen e a.seen];exact a.depth,a.near.symm t⟩
  have z : DNS.enter F x y n i = F i := Function.update_of_ne y' _ _
  rw [z] at q ⊢
  have u := g.parent i p q r
  rw [enter_seen e u.2.1]
  exact u

theorem Wave.newEdges (g : Wave h B s root F n ((x,y) :: c) d)
    (t : Sparse h B s root N a) (e : (F y).seen = false) :
    let H := enter F x y n
    let r := (outgoing y (N y) d).result
    Wave h B s root H n c r ∧ (N y).length ≤ 3*a+1 := by
  have u := g.current x y List.mem_cons_self
  have m : root y = false := by
    cases z : root y with
    | false => rfl
    | true => have j := (g.forest.starts _ u.right z).1;rw [e] at j;contradiction
  have h₀ := enter_seen (x := x) (n := n) e u.seen
  refine ⟨⟨g.forest.enter t.alt u e,?_,g.current.tail.enter e _ _,?_,?_⟩,
    t.bounded _ u.right m⟩
  · intro i p q
    by_cases z : i = y
    · subst i;simp
    have j : enter F x y n i = F i := Function.update_of_ne z _ _
    rw [j] at q ⊢
    exact g.bound i p q
  · intro i j p
    rcases (outgoing_mem _ _ _ _ _).mp p with ⟨rfl,f⟩|f
    · have z := (t.near _ u.right m _).mp f
      exact ⟨u.right,by simp,by simp,z.1,z.2⟩
    exact g.later.enter e x n i j f
  intro i p q j w r
  by_cases z : i = y
  · subst i
    exact Or.inr (Or.inr ((outgoing_mem _ _ _ _ _).mpr
      (Or.inl ⟨rfl,(t.near _ u.right m _).mpr ⟨w,r⟩⟩)))
  have v : enter F x y n i = F i := Function.update_of_ne z _ _
  rw [v] at q
  rcases g.covers i p q j w r with b|b|b
  · left
    unfold AdjacentDepth
    rw [enter_seen e b.1,v]
    exact b
  · rcases List.mem_cons.mp b with d'|d'
    · obtain ⟨vi,vj⟩ := Prod.mk.inj d'
      subst i;subst j
      left
      unfold AdjacentDepth
      rw [enter_at,h₀]
      exact ⟨rfl,u.depth.ge⟩
    exact Or.inr (Or.inl d')
  exact Or.inr (Or.inr ((outgoing_mem _ _ _ _ _).mpr (Or.inr b)))

end FastLDMI.Arms.DNS
