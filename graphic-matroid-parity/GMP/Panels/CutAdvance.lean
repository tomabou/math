import GMP.Panels.CutPeriod

/-!
# The exact ancestor stack and the exact admission predicate
-/

namespace GMP.Panels.Cuts

variable {F : Forest} {l : List ℕ} {x y t f : ℕ} {d k : Date}

theorem Ordered.proper_ancestors (ord : Ordered F l) (d : Date) :
    Proper F (ancestors F d l) := fun _ m => ord.proper _ (mem_past.mp (mem_ancestors.mp m).1).1

theorem Ordered.proper_future (ord : Ordered F l) (t : ℕ) : Proper F (future F t l) :=
  fun _ m => ord.proper _ (mem_future.mp m).1

theorem eligible_twice (h : Allows F l x y) : eligible F y (eligible F x l) = eligible F y l := by
  unfold eligible
  rw [List.filter_filter]
  refine List.filter_congr ?_
  intro i hi
  by_cases e : Covers F i y
  · simp [e,h i hi e]
  · simp [e]

theorem Advance.stack (ord : Ordered F l) (adv : Advance F l d k) :
    ancestors F k l =
      (eligible F k.2 (later F d.1 k.1 l)).reverse ++ eligible F k.2 (ancestors F d l) := by
  rw [ancestors,ord.earlier adv.1,ancestors]
  simp only [eligible,List.filter_append,List.filter_reverse,List.reverse_append]
  change _ = _ ++ (eligible F k.2 (eligible F d.2 (past F d.1 l))).reverse
  rw [eligible_twice adv.2]
  rfl

theorem Advance.allow (ord : Ordered F l) (adv : Advance F l d k) (y : ℕ) :
    Allows F (past F k.1 l) k.2 y ↔ Allows F (past F d.1 l) d.2 y ∧
      Allows F (ancestors F d l ++ later F d.1 k.1 l) k.2 y := by
  rw [ord.earlier adv.1,allows_append,allows_append]
  constructor
  · rintro ⟨old,now⟩
    refine ⟨fun i m inside => adv.2 i m (old _ m inside),?_,now⟩
    exact fun i m inside => old _ (mem_ancestors.mp m).1 inside
  · rintro ⟨old,prev,now⟩
    exact ⟨fun i m inside => prev _ (mem_ancestors.mpr ⟨m,old _ m inside⟩) inside,now⟩

def price (F : Forest) (d : Date) (l : List ℕ) :=
  left (ancestors F d l) (future F d.1 l)

def current (lo hi : ℕ) (k : Date) : Facts := (lo,hi,k.2,k.1)

end GMP.Panels.Cuts
