import FastLDMI.Blocking.Exterior

/-!
B12 as an inductive construction over the ground field. A state records
which rows occur on a path and which pairs occur on two paths with
nonzero transfer minors. The last field says that dependence among live
rows is transitive. It is the fact needed for merging colours.
-/

namespace FastLDMI.Blocking.Root

structure Reach (X : Type) where
  live : X → Prop
  apart : X → X → Prop
  left : ∀ {x y}, apart x y → live x
  flip : ∀ {x y}, apart x y → apart y x
  same : ∀ x, ¬ apart x x
  split : ∀ {x y z}, apart x z → live y → apart x y ∨ apart y z

namespace Reach
variable {K X Y : Type} [Field K]
variable {R : Reach X} {x y z : X} {p q : Y} {A : X → Y → K}

theorem right (R : Reach X) {x y : X} (h : R.apart x y) : R.live y := R.left (R.flip h)

theorem ne (R : Reach X) {x y : X} (h : R.apart x y) : x ≠ y := by
  rintro rfl
  exact R.same _ h

theorem trans (R : Reach X) {x y z : X} (h : ¬ R.apart x y) (l : R.live y)
    (g : ¬ R.apart y z) : ¬ R.apart x z :=
  fun a => g ((R.split a l).resolve_left h)

def start (P : X → Prop) : Reach X where
  live := P
  apart x y := P x ∧ P y ∧ x ≠ y
  left := fun h => h.1
  flip := fun h => ⟨h.2.1,h.1,h.2.2.symm⟩
  same := fun _ h => h.2.2 rfl
  split := by
    intro x y z h hy
    by_cases e : x = y
    · exact Or.inr ⟨hy,h.2.1,fun g => h.2.2 (e.trans g)⟩
    · exact Or.inl ⟨h.1,hy,e⟩

def alive (R : Reach X) (A : X → Y → K) (p : Y) : Prop :=
  ∃ i, R.live i ∧ A i p ≠ 0

def linked (R : Reach X) (A : X → Y → K) (p q : Y) : Prop :=
  ∃ i j, R.apart i j ∧ minor A i j p q ≠ 0

private theorem split_linked {r : Y} (h : R.linked A p q) (l : R.alive A r) :
    R.linked A p r ∨ R.linked A r q := by
  obtain ⟨i,j,hij,d⟩ := h
  obtain ⟨u,hu,nu⟩ := l
  by_cases hn : (A i r,A j r) ≠ (0:K × K)
  · rw [minor_transpose] at d
    rcases cross_split d hn with v|v
    · exact Or.inl ⟨i,j,hij,by rw [minor_transpose]; exact v⟩
    · exact Or.inr ⟨i,j,hij,by rw [minor_transpose]; exact v⟩
  have e : A i r = 0 := congrArg Prod.fst (not_ne_iff.mp hn)
  have f : A j r = 0 := congrArg Prod.snd (not_ne_iff.mp hn)
  have step (a : X) (ha : R.apart a u) (n : pairAt A p q a ≠ 0) (z : A a r = 0) :
      R.linked A p r ∨ R.linked A r q := by
    by_cases v : A a p = 0
    · have w : A a q ≠ 0 := fun g => n (Prod.ext v g)
      exact Or.inr ⟨a,u,ha,by simp [minor,cross,pairAt,z,w,nu]⟩
    · exact Or.inl ⟨a,u,ha,by simp [minor,cross,pairAt,z,v,nu]⟩
  rcases R.split hij hu with a|a
  · exact step i a (cross_left d) e
  · exact step j (R.flip a) (cross_right d) f

def push (R : Reach X) (A : X → Y → K) : Reach Y where
  live := R.alive A
  apart := R.linked A
  left := by
    rintro p q ⟨i,j,hij,d⟩
    rcases minor_col d with a|a
    · exact ⟨i,R.left hij,a⟩
    · exact ⟨j,R.right hij,a⟩
  flip := by
    rintro p q ⟨i,j,hij,d⟩
    exact ⟨i,j,hij,minor_swap d⟩
  same := by
    rintro p ⟨i,j,_,d⟩
    exact d (minor_eq A i j p)
  split := split_linked

theorem push_live : (R.push A).live p ↔ ∃ i, R.live i ∧ A i p ≠ 0 := Iff.rfl
theorem push_apart : (R.push A).apart p q ↔ ∃ i j, R.apart i j ∧ minor A i j p q ≠ 0 :=
  Iff.rfl

/-- A colour table may distinguish more rows than necessary. -/
def Sound (R : Reach X) (c : X → X) := ∀ ⦃u v⦄, R.apart u v → c u ≠ c v

theorem initial (R : Reach X) : R.Sound id := fun _ _ h => R.ne h

end Reach
end FastLDMI.Blocking.Root
