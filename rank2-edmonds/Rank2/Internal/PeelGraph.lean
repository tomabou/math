import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! A matching problem in which each row has at most two incident
columns. Duplicating an endpoint represents degree one. The partial
assignment is maintained by deleting a row and a column at a time. -/
set_option autoImplicit false
namespace Rank2.Peel

abbrev Map (n : ℕ) := Fin n → Fin n
abbrev Mask (n : ℕ) := Fin n → Bool

structure Graph (n : ℕ) where
  left : Map n
  right : Map n

variable {n : ℕ} {G : Graph n} {i j k r : Fin n}

def Graph.Inc (G : Graph n) (i r : Fin n) := G.left r = i ∨ G.right r = i

instance (G : Graph n) (i r : Fin n) : Decidable (G.Inc i r) := by
  unfold Graph.Inc
  infer_instance

def Graph.other (G : Graph n) (i r : Fin n) :=
  if G.left r = i then G.right r else G.left r

theorem Graph.Inc.other (h : G.Inc i r) (h' : G.Inc j r) (hne : j ≠ i) :
    j = G.other i r := by
  unfold Graph.other
  rcases h with l|l <;> rcases h' with t|t <;> split <;> grind

theorem Graph.Inc.two (h : G.Inc i r) (h' : G.Inc j r) (hk : G.Inc k r)
    (hh : i ≠ k) (hh' : j ≠ k) : i = j :=
  (hk.other h hh).trans (hk.other h' hh').symm

def Graph.Match (G : Graph n) (σ : Map n) :=
  Function.Bijective σ ∧ ∀ i, G.Inc i (σ i)

structure Lane (n : ℕ) where
  cols : Mask n
  rows : Mask n
  answer : Map n

namespace Lane
open Finset
variable {s : Lane n} {σ : Map n}

def init (n : ℕ) : Lane n := ⟨fun _ => true,fun _ => true,id⟩

def drop (s : Lane n) (i r : Fin n) : Lane n :=
  ⟨Function.update s.cols i false, Function.update s.rows r false,
    Function.update s.answer i r⟩

def connected (s : Lane n) (G : Graph n) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun r => s.rows r = true ∧ G.Inc i r

@[simp] theorem mem : r ∈ s.connected G i ↔ s.rows r = true ∧ G.Inc i r := by
  simp [connected]

def count (s : Lane n) (G : Graph n) (i : Fin n) := (s.connected G i).card

def total (s : Lane n) (G : Graph n) (i : Fin n) := ∑ r ∈ s.connected G i, r.val

structure Extends (s : Lane n) (G : Graph n) (σ : Map n) : Prop where
  valid : G.Match σ
  alive : ∀ i, s.rows (σ i) = s.cols i
  agrees : ∀ i, s.cols i = false → σ i = s.answer i

def Viable (s : Lane n) (G : Graph n) := ∃ σ, s.Extends G σ

theorem Extends.drop (h : s.Extends G σ) (i : Fin n) :
    (s.drop i (σ i)).Extends G σ := by
  refine ⟨h.valid,fun j => ?_,fun j hj => ?_⟩
  · by_cases he : j = i
    · simp [Lane.drop,he]
    · simp [Lane.drop,Function.update_of_ne he,
        Function.update_of_ne (h.valid.1.1.ne he),h.alive]
  by_cases he : j = i
  · simp [Lane.drop,he]
  · simp only [Lane.drop, Function.update_of_ne he] at hj ⊢
    exact h.agrees _ hj

theorem Extends.contains (h : s.Extends G σ) (hi : s.cols i = true) :
    σ i ∈ s.connected G i :=
  mem.mpr ⟨(h.alive i).trans hi,h.valid.2 i⟩

theorem Extends.unique (h : s.Extends G σ) (hi : s.cols i = true)
    (hc : s.count G i = 1) : s.total G i = (σ i).val := by
  have hm := h.contains hi
  obtain ⟨a,ha⟩ := card_eq_one.mp hc
  rw [ha,mem_singleton] at hm
  simp [total,ha,hm]

end Lane
end Rank2.Peel
