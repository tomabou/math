import GMP.Panels.CutWindow

/-!
# Disjoint event segments for all maximal shells
-/

namespace GMP.Panels.Cuts

open GMP.Cost Dispatch Colors Ancestry Finset

abbrev Header := ℕ × ℕ × Clock
abbrev Roster := Array Header
abbrev Dates := ℕ → Date
abbrev Info := Roster × Array CutAt × Slots
abbrev Agenda (S : Type) := Info × Domain S

structure Scheme (F : Forest) where
  count : ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  ids : ℕ → List ℕ
  proper : ∀ i < count, Ordered F (ids i)
  separate : ∀ i < count, ∀ j < count, j ≠ i → hi j ≤ lo i ∨ hi i ≤ lo j

variable {S : Type} {n i j : ℕ} {F : Forest} {G : Scheme F}
  {D : Dates} {k : Date} {r : Roster} {s : Slots} {a b : Links} {h : Clock}

def table (F : Forest) (r : Roster) (s : Slots) : Info := (r,F.records,s)

def Due (G : Scheme F) (D : Dates) (a : Links) : Prop :=
  ∀ y < F.limit, Live a y ↔ ∀ i, i < G.count → Allows F (past F (D i).1 (G.ids i)) (D i).2 y

structure Scheduled (G : Scheme F) (D : Dates) (r : Roster) (s : Slots) : Prop where
  size : r.size = G.count
  slot : ∀ i < G.count, ∃ h, r[i]? = some (G.lo i,G.hi i,h) ∧
    Window F (G.ids i) (G.lo i) (G.hi i) s h (D i)

def banked (G : Scheme F) (D : Dates) :=
  ∑ i ∈ range G.count, price F (D i) (G.ids i)

theorem banked_update (G : Scheme F) (D : Dates) (k : Date) (inside : i < G.count) :
    banked G (Function.update D i k) + price F (D i) (G.ids i) =
      banked G D + price F k (G.ids i) := by
  have mem : i ∈ range G.count := mem_range.mpr inside
  have isolated (d : Dates) : banked G d =
      (∑ j ∈ (range G.count).erase i, price F (d j) (G.ids j)) + price F (d i) (G.ids i) :=
    (sum_erase_add _ _ mem).symm
  rw [isolated,isolated D,Function.update_self]
  have eq : (∑ j ∈ (range G.count).erase i, price F (Function.update D i k j) (G.ids j)) =
      ∑ j ∈ (range G.count).erase i, price F (D j) (G.ids j) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [eq]
  omega

theorem Due.update (d : Due G D a) (inside : i < G.count)
    (adv : Advance F (G.ids i) (D i) k)
    (cut : Tightened F a b k.2 (ancestors F (D i) (G.ids i) ++
      later F (D i).1 k.1 (G.ids i))) : Due G (Function.update D i k) b := by
  intro y hy
  rw [cut _ hy,d y hy]
  have eq := adv.allow (G.proper i inside) y
  constructor
  · rintro ⟨all,h⟩ j hj
    by_cases e : j = i
    · subst j
      rw [Function.update_self]
      exact eq.mpr ⟨all i inside,h⟩
    rw [Function.update_of_ne e]
    exact all j hj
  · intro all
    have here := all i inside
    rw [Function.update_self] at here
    obtain ⟨old,extra⟩ := eq.mp here
    refine ⟨?_,extra⟩
    intro j hj
    by_cases e : j = i
    · subst j; exact old
    · simpa only [Function.update_of_ne e] using all j hj

theorem Scheduled.update {t : Slots} (d : Scheduled G D r s) (inside : i < G.count)
    (outside : Outside s t (G.lo i) (G.hi i))
    (cal : Window F (G.ids i) (G.lo i) (G.hi i) t h k) :
    Scheduled G (Function.update D i k)
      (r.setIfInBounds i (G.lo i,G.hi i,h)) t := by
  refine ⟨Array.size_setIfInBounds.trans d.size,?_⟩
  intro j hj
  by_cases e : j = i
  · subst j
    rw [Function.update_self]
    exact ⟨h,by simp [d.size,inside],cal⟩
  · obtain ⟨clock,head,win⟩ := d.slot j hj
    rw [Function.update_of_ne e]
    exact ⟨clock,by simp [Ne.symm e,head],Calendar.transfer win outside
      (G.separate _ inside _ hj e)⟩

end GMP.Panels.Cuts
