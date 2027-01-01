import FastLDMI.Blocking.Pins

/-!
The complete signed matrix of the record gadget. The two types of
forced edge are both independent of the field and never compete
with a physical entry.
-/
namespace FastLDMI.Blocking.Ladder
open LDMI Finset Layers
noncomputable section

variable {U C V K : Type} [DecidableEq U] {m : U → U} {l : Ladder C U}
    {i j x y : U} {c : C} {k : ℕ}


variable [Field K] [DecidableEq V] [Fintype V]
    {rows : U → Word V K} {A : Mat V K} {D : ℤ} {g : U → ℤ}

open scoped Classical

def connect (l : Ladder C U) (m : U → U) (rows : U → Word V K) (A : Mat V K) :
    Mat U K := fun i j =>
  ((if l.arrow m i j then 1 else 0) - (if l.arrow m j i then 1 else 0)) +
    pull A (values rows) i j

structure Dye (l : Ladder C U) (m : U → U) (rows : U → Word V K) (A : Mat V K)
    (g : U → ℤ) (D : ℤ) : Prop extends l.Pins m where
  alt : Alt A
  mute : ∀ ⦃i⦄, i ∉ l.ordinary → rows i = none
  blind : ∀ ⦃c k⦄, l.Stage c k → l.Needs c k → rows (l.atStep c k) = none
  balance : ∀ ⦃i⦄, i ∈ l.q.base → g i + g (m i) = D + 1
  locks : ∀ ⦃i j⦄, l.arrow m i j → g i + g j = D
  physical : ∀ ⦃i j⦄, Edge (pull A (values rows)) i j → g i + g j = D

namespace Dye
variable (r : Dye l m rows A g D)
include r

theorem hide (a : l.arrow m i j) : rows j = none := by
  rcases a with ⟨y,m,_,rfl⟩|⟨c,k,s,h,rfl⟩
  · exact r.mute (r.below (Selector.left (r.inX m)))
  apply r.blind s
  cases k with
  | zero => exact .inr (by rw [show l.inherited c = some i from h]; simp)
  | succ k => exact needs_succ ..

theorem alternating : Alt (l.connect m rows A) where
  diag i := by simp [connect,(pull_alt r.alt _).diag]
  skew i j := by
    rw [connect,connect,(pull_alt r.alt _).skew i j]
    ring

theorem pinned (e : rows i = none) :
    Edge (l.connect m rows A) i j ↔ l.arrow m i j ∨ l.arrow m j i := by
  have z : pull A (values rows) i j = 0 := by
    simp [pull,values,e,Word.decode,contact_zero_left]
  by_cases b : l.arrow m i j
  · simp [Edge,connect,b,r.one_way b,z]
  by_cases a : l.arrow m j i <;> simp [Edge,connect,b,a,z]

omit r [DecidableEq U] in
theorem fallback (a : ¬ l.arrow m i j) (b : ¬l.arrow m j i) :
    l.connect m rows A i j = pull A (values rows) i j := by simp [connect,a,b]

theorem position (h : Edge (l.connect m rows A) i j) : i ∈ l.domain m := by
  by_contra n
  have q := r.mute (fun m => n (Pins.inc m))
  rcases (r.pinned q).mp h with a|a
  · exact n (r.range a).1
  exact n (r.range a).2

theorem grade (h : Edge (l.connect m rows A) i j) : g i + g j = D := by
  by_cases a : l.arrow m i j
  · exact r.locks a
  by_cases b : l.arrow m j i
  · rw [add_comm]; exact r.locks b
  apply r.physical
  rw [Edge,fallback a b] at h
  exact h

def records (r : Dye l m rows A g D) : Records U K where
  A := l.connect m rows A
  D := D
  g := g
  m := m
  E := l.q.quad m
  alt := r.alternating
  contact := fun h => r.grade h
  paired := r.paired
  record := by
    intro i h
    rcases mem_union.mp h with b|b
    · exact r.balance b
    obtain ⟨x,u,rfl⟩ := mem_image.mp b
    rw [r.invol,add_comm]
    exact r.balance u

theorem agrees : l.Physical r.records rows A := by
  intro i a n j b h
  exact fallback (fun q => h (r.target b q)) (fun q => n (r.target a q))

theorem selector : l.q.Map r.records rows where
  disjoint := r.disjoint
  inX := r.inX
  partition := rfl
  privateSlot := r.privateSlot
  hidden := fun _ h => r.mute (r.below h)
  exit := by
    intro y h j
    exact (r.pinned (r.mute (r.below (Selector.right h)))).trans
      ((or_iff_left (r.not_to_exit h)).trans (r.from_exit h))
  entrance := by
    intro x h j e
    have n : ¬l.arrow m (m x) j := fun a =>
      r.tail a (mem_union_right _ (mem_image_of_mem _ h))
    exact r.to_entrance h (((r.pinned (r.mute (r.below (Selector.left h)))).mp e).resolve_left n)

theorem composed : l.Wiring r.records rows where
  toMap := r.selector
  whereX := r.whereX
  allX := r.allX
  apartX := r.apartX
  external := r.external
  tip := r.tip
  unique := r.unique
  blind := r.blind
  contacts := by
    intro c k s u y _
    have n : ¬l.arrow m (l.atStep c k) y := fun a =>
      r.tail a (mem_union_left _ (r.whereX s))
    exact (r.pinned (r.blind s u)).trans ((or_iff_right n).trans (r.to_step s))

end Dye

end
end FastLDMI.Blocking.Ladder
