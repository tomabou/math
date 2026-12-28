import GMP.Near.Aggregate.Scan

/-!
# The contract of a single aggregate request
-/

namespace GMP.Near.Aggregate

open GMP.Cost

structure Job (Q V : Type) where
  a : Reply
  q : Q
  valid : V → Prop
  bank : V → ℕ
  select : Entry → ℕ → Prop
  fee : ℕ
  peak : ℕ

variable {Q V : Type}

def Job.cost (J : Job Q V) (r : ℕ) := if r = 0 then 0 else J.peak

def Job.Law (J : Job Q V) (h : Handler Q V) :=
  ∀ e : Entry, issued J.a e.1 e.2 → ∀ v, J.valid v →
    let z := h.call ((J.q,e),v)
    J.valid z.1.1 ∧ Union.Result (J.select e) z.1.2 ∧
    z.2+J.bank z.1.1 ≤ J.bank v + J.fee + J.cost z.1.2

def Job.record (J : Job Q V) (i : ℕ) := J.a[i]?.getD (0,false)

def Job.after (J : Job Q V) (i r : ℕ) :=
  ∃ j, i ≤ j ∧ j < J.a.size ∧ J.select (J.record j) r

def Job.somewhere (J : Job Q V) (r : ℕ) :=
  ∃ u b, issued J.a u b ∧ J.select (u,b) r

variable {J : Job Q V} {i r : ℕ}

theorem Job.read (lt : i < J.a.size) :
    issued J.a (J.record i).1 (J.record i).2 := by
  simp only [record,Array.getElem?_eq_getElem lt,Option.getD_some]
  exact Array.mem_toList_iff.mpr (Array.getElem_mem _)

theorem Job.all (J : Job Q V) : J.after 0 = J.somewhere := by
  ext r
  constructor
  · rintro ⟨i,_,lt,p⟩
    exact ⟨_,_,Job.read lt,p⟩
  rintro ⟨u,b,h,p⟩
  obtain ⟨i,m⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp h)
  refine ⟨i,Nat.zero_le _,(Array.getElem?_eq_some_iff.mp m).choose,?_⟩
  rwa [record,m,Option.getD_some]

theorem Job.omit (empty : ∀ r, ¬ J.select (J.record i) r) :
    J.after i = J.after (i+1) := by
  ext r
  constructor
  · rintro ⟨j,le,lt,p⟩
    have ne : i ≠ j := fun eq => empty _ (eq.symm ▸ p)
    exact ⟨j,lt_of_le_of_ne le ne,lt,p⟩
  rintro ⟨j,le,rest⟩
  exact ⟨j,Nat.le_of_succ_le le,rest⟩

theorem Job.found (lt : i < J.a.size) (nz : 0 < r)
    (yes : Union.Result (J.select (J.record i)) r) : Union.Result (J.after i) r := by
  rw [Union.Result,ite_eq_right nz.ne'] at yes ⊢
  exact ⟨i,le_rfl,lt,yes⟩

end GMP.Near.Aggregate
