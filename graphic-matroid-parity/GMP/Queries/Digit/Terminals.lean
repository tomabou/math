import GMP.Queries.Digit.Layer
import GMP.Queries.Digit.Guarantee

/-!
# Materialized terminal tables

Each terminal collection has a fixed interval of slots. Array entries
contain an occupancy flag and one fixed-width record. The logical
multiset view is used in specifications only. There is no whole-array
read in any of the procedures.
-/

namespace GMP.Queries.Digit.Dynamic

open GMP.Cost GMP.Structures.Mutations

abbrev Registry (A : Type) := Array (Maybe (Row A))

variable {A R K : Type} {M F j N : ℕ} {f : A → List R}

def record (s : Registry A × Command (Row A)) : Run (Registry A) :=
  Cost.write s.1 s.2.2.1 s.2

def initial (blank : A) (M : ℕ) : Run (Registry A) :=
  alloc M (false,0,0,0,blank)

section
variable [Field K] [DecidableEq K]
theorem record_checked (h : Scalar K A) : Checked K (record (A := A)) := by certify_cost
theorem initial_checked (h : Scalar K A) (b : A) : Checked K (initial b) := by certify_cost
end

def Index (M : ℕ) (a : Registry A) (s : Multiset (Row A)) : Prop :=
  a.size = M ∧ (∀ i < M, ∀ x, a[i]? = some (true,x) ↔ x ∈ s ∧ slot x = i)

theorem initial_index (M : ℕ) (b : A) : Index M (initial b M).1 0 := by
  refine ⟨by simp [initial,alloc],?_⟩
  intro i hi x
  simp [initial,alloc,hi]

theorem Legal.unique {x y : Row A} {s : Multiset (Row A)}
    (ok : Legal M F j N f s) (hx : x ∈ s) (hy : y ∈ s) (e : slot x = slot y) :
    x = y := by
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hx
  rcases Multiset.mem_cons.mp hy with eq|mem
  · exact eq.symm
  have nd := ok.distinct
  rw [Multiset.map_cons,Multiset.nodup_cons] at nd
  exact False.elim (nd.1 (Multiset.mem_map.mpr ⟨y,mem,e.symm⟩))

theorem record_spec : Supports record (Legal M F j N f) (Index M) 1 := by
  refine ⟨fun le ok => ok.shrink le,?_⟩
  rintro a x y ⟨b,w⟩ ⟨len,idx⟩ lx ly c
  refine ⟨⟨by simp [record,Cost.write,len],?_⟩,le_rfl⟩
  intro i hi z
  change (a.setIfInBounds (slot w) (b,w))[i]? = some (true,z) ↔ _
  cases b
  · change x = w ::ₘ y at c
    subst x
    have sm := (lx.good w (by simp)).1
    rw [Array.getElem?_setIfInBounds,len,ite_eq_left sm]
    by_cases e : slot w = i
    · subst i
      simp only [ite_true,Option.some.injEq,Prod.mk.injEq,Bool.false_eq_true,false_and,
        false_iff,not_and]
      intro hz he
      have nd := lx.distinct
      rw [Multiset.map_cons,Multiset.nodup_cons] at nd
      exact nd.1 (Multiset.mem_map.mpr ⟨z,hz,he⟩)
    · rw [ite_eq_right e,idx _ hi,Multiset.mem_cons]
      exact ⟨fun h => ⟨h.1.resolve_left (fun f => e (f ▸ h.2)),h.2⟩,
        fun h => ⟨.inr h.1,h.2⟩⟩
  · change y = w ::ₘ x at c
    subst y
    have sm := (ly.good w (by simp)).1
    rw [Array.getElem?_setIfInBounds,len,ite_eq_left sm]
    by_cases e : slot w = i
    · subst i
      simp only [ite_true,Option.some.injEq,Prod.mk.injEq,true_and]
      exact ⟨fun eq => eq ▸ ⟨Multiset.mem_cons_self _ _,rfl⟩,
        fun h => ly.unique (Multiset.mem_cons_self _ _) h.1 h.2.symm⟩
    · rw [ite_eq_right e,idx _ hi,Multiset.mem_cons]
      exact ⟨fun h => ⟨.inr h.1,h.2⟩,fun h => ⟨h.1.resolve_left (fun f => e (f ▸ h.2)),h.2⟩⟩

end GMP.Queries.Digit.Dynamic
