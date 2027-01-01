import FastLDMI.Arms.Root
import LDMI.Support

/-! # Ordinary pairs arranged in levels

The first level has number zero. A selected pair at a positive level
requires a selected predecessor in the same group. Labels sharing a
level and group will have equal hub rows in the ordinary table.
-/
open Finset
namespace FastLDMI.Arms

structure Track (G L : Type) where
  group : L → G
  level : L → ℕ

namespace Track
variable {G L : Type} (a : Track G L) (d : Finset L)

def follows (x y : L) := a.group x = a.group y ∧ a.level x = a.level y + 1

structure Prefix : Prop where
  unique : ∀ x ∈ d, ∀ y ∈ d, a.group x = a.group y → a.level x = a.level y → x = y
  prev : ∀ x ∈ d, 0 < a.level x → ∃ y ∈ d, a.follows x y

def first := d.filter (fun i => a.level i = 0)
def rest := d.filter (fun i => 0 < a.level i)

variable [DecidableEq G]

instance (x y : L) : Decidable (a.follows x y) := by unfold follows; infer_instance

def top := d.filter (fun i => ∀ j ∈ d, a.group j = a.group i → a.level j ≤ a.level i)
def covered (s : Finset L) := d.filter (fun j => ∃ i ∈ s, a.follows i j)

variable {a d} {x y z : L}

omit [DecidableEq G] in
@[simp] theorem mem_first : x ∈ a.first d ↔ x ∈ d ∧ a.level x = 0 := mem_filter

omit [DecidableEq G] in
@[simp] theorem mem_rest : x ∈ a.rest d ↔ x ∈ d ∧ 0 < a.level x := mem_filter

@[simp] theorem mem_top : x ∈ a.top d ↔ x ∈ d ∧
    ∀ j ∈ d, a.group j = a.group x → a.level j ≤ a.level x := mem_filter

@[simp] theorem mem_covered {s : Finset L} :
    x ∈ a.covered d s ↔ x ∈ d ∧ ∃ i ∈ s, a.follows i x := mem_filter

omit [DecidableEq G] in
theorem follows.same (u : a.follows x y) (v : a.follows x z) :
    a.group y = a.group z ∧ a.level y = a.level z :=
  ⟨u.1.symm.trans v.1,Nat.succ.inj (u.2.symm.trans v.2)⟩

omit [DecidableEq G] in
theorem follows.next (u : a.follows x z) (v : a.follows y z) :
    a.group x = a.group y ∧ a.level x = a.level y :=
  ⟨u.1.trans v.1.symm,u.2.trans v.2.symm⟩

theorem top_exists (hx : x ∈ d) (a : Track G L) :
    ∃ y ∈ a.top d, a.group y = a.group x := by
  let s := d.filter (fun u => a.group u = a.group x)
  obtain ⟨y,m,t⟩ := exists_max_image s a.level ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨hy,e⟩ := mem_filter.mp m
  exact ⟨y,mem_top.mpr ⟨hy,fun j n b => t j (mem_filter.mpr ⟨n,b.trans e⟩)⟩,e⟩

theorem top_no (hx : x ∈ a.top d) (hy : y ∈ d) (f : a.follows y x) : False := by
  have h := (mem_top.mp hx).2 y hy f.1
  rw [f.2] at h
  exact Nat.not_succ_le_self _ h

namespace Prefix
variable (p : a.Prefix d)
include p

omit [DecidableEq G] in
theorem reach (hx : x ∈ d) (k : ℕ) (le : k ≤ a.level x) :
    ∃ y ∈ d, a.group y = a.group x ∧ a.level y = k := by
  induction e : a.level x generalizing x with
  | zero => exact ⟨x,hx,rfl,by omega⟩
  | succ n ih =>
    by_cases eq : k = a.level x
    · exact ⟨x,hx,rfl,eq.symm⟩
    obtain ⟨z,hz,g,b⟩ := p.prev x hx (by omega)
    obtain ⟨y,hy,f,t⟩ := ih hz (by omega) (by omega)
    exact ⟨y,hy,f.trans g.symm,t⟩

omit [DecidableEq G] in
theorem first_exists (hx : x ∈ d) : ∃ y ∈ a.first d, a.group y = a.group x := by
  obtain ⟨y,m,g,t⟩ := p.reach hx 0 (Nat.zero_le _)
  exact ⟨y,mem_first.mpr ⟨m,t⟩,g⟩

omit [DecidableEq G] in
theorem first_unique (hx : x ∈ a.first d) (hy : y ∈ a.first d)
    (e : a.group x = a.group y) : x = y :=
  p.unique _ (mem_first.mp hx).1 _ (mem_first.mp hy).1 e
    ((mem_first.mp hx).2.trans (mem_first.mp hy).2.symm)

theorem top_unique (hx : x ∈ a.top d) (hy : y ∈ a.top d)
    (e : a.group x = a.group y) : x = y := by
  obtain ⟨m,u⟩ := mem_top.mp hx
  obtain ⟨n,v⟩ := mem_top.mp hy
  exact p.unique _ m _ n e (le_antisymm (v x m e) (u y n e.symm))

omit [DecidableEq G] in
theorem prev_unique (hx : x ∈ d) (hy : y ∈ d)
    (u : a.follows z x) (v : a.follows z y) : x = y :=
  p.unique _ hx _ hy (u.same v).1 (u.same v).2

omit [DecidableEq G] in
theorem next_unique (hx : x ∈ d) (hy : y ∈ d)
    (u : a.follows x z) (v : a.follows y z) : x = y :=
  p.unique _ hx _ hy (u.next v).1 (u.next v).2

theorem not_top (hx : x ∈ d) (low : x ∉ a.top d) :
    ∃ y ∈ a.rest d, a.follows y x := by
  obtain ⟨z,m,e⟩ := top_exists hx a
  have lt : a.level x < a.level z := by
    have le := (mem_top.mp m).2 x hx e.symm
    exact lt_of_le_of_ne le fun k => low ((p.unique _ (mem_top.mp m).1 _ hx e k.symm) ▸ m)
  obtain ⟨y,n,g,b⟩ := p.reach (mem_top.mp m).1 (a.level x+1) lt
  exact ⟨y,mem_rest.mpr ⟨n,by omega⟩,g.trans e,b⟩

end Prefix
end Track
end FastLDMI.Arms
