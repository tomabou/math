import FastLDMI.Arms.Context

/-! # Ordered bases with support witnesses

Larger levels have higher priority. A level can contain several arms.
The empty choice may be represented by an extra arm of level zero.
At a realized arm, the discrepancy from its nominal vector can be
detected only by a probe also detecting a strictly higher arm.
-/
open Finset
namespace FastLDMI.Arms

structure Flag (D X J : Type) where
  arm : J → X
  level : J → ℕ
  support : J → Finset D

namespace Flag
variable {D X J R : Type} (F : Flag D X J) (test : X → R → Prop)

def improves (i j : J) := F.level i < F.level j
def permits (i j : J) := i = j ∨ F.improves i j
def higher (i : J) (r : R) := ∃ j, F.improves i j ∧ test (F.arm j) r

theorem permits_self (i : J) : F.permits i i := Or.inl rfl

theorem improves_irrefl (i : J) : ¬F.improves i i := lt_irrefl _

structure Exact (offer : Finset D → X → Prop) : Prop where
  exists_arm : ∀ i, ∃ x, offer (F.support i) x
  covers : ∀ d x, offer d x → ∀ r, test x r → ∃ j, test (F.arm j) r
  leading : ∀ i x, offer (F.support i) x → ∀ r, ¬F.higher test i r →
    (test x r ↔ test (F.arm i) r)
  strict : ∀ i d x, F.support i ⊂ d → offer d x →
    ∀ r, test x r → F.higher test i r

variable {F test} {offer : Finset D → X → Prop} {i j : J}
    {r : R} {d : Finset D} {x : X}

theorem Exact.next (h : F.Exact test offer)
    (a : F.support i ⊆ d) (o : offer d x) (w : test x r) :
    ∃ j, F.permits i j ∧ test (F.arm j) r := by
  by_cases higher : F.higher test i r
  · obtain ⟨j,p,t⟩ := higher
    exact ⟨j,.inr p,t⟩
  have eq : F.support i = d := eq_of_subset_of_not_ssubset a
    (fun s => higher (h.strict i d x s o r w))
  exact ⟨i,F.permits_self i,(h.leading i x (eq.symm ▸ o) r higher).mp w⟩

theorem Exact.from_arm [Fintype J] (h : F.Exact test offer)
    (ok : test (F.arm i) r) :
    ∃ j x, F.permits i j ∧ offer (F.support j) x ∧ test x r := by
  classical
  by_contra bad
  have lower : ∀ j, F.permits i j → test (F.arm j) r → F.higher test j r := by
    intro j p hold
    obtain ⟨y,w⟩ := h.exists_arm j
    by_contra no
    exact bad ⟨j,y,p,w,(h.leading j y w r no).mpr hold⟩
  let good := univ.filter (fun j => F.permits i j ∧ test (F.arm j) r)
  have first : i ∈ good := mem_filter.mpr ⟨mem_univ _,F.permits_self i,ok⟩
  obtain ⟨j,m,w⟩ := exists_max_image good F.level ⟨i,first⟩
  obtain ⟨p,jt⟩ := (mem_filter.mp m).2
  obtain ⟨k,t,v⟩ := lower j p jt
  have s : F.improves i k := by
    rcases p with e|q
    · exact e.symm ▸ t
    exact lt_trans q t
  exact (show F.level j < F.level k from t).not_ge
    (w k (mem_filter.mpr ⟨mem_univ _,.inr s,v⟩))

end Flag
end FastLDMI.Arms
