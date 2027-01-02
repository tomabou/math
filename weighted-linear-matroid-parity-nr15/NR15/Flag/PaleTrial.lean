import NR15.Flag.PalePairSpec
import NR15.Flag.BlockKeys

/-! A short directory of old black arms plus the no-arm choice. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale
open NR53 NR15.Root Finset NR15.Run
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {r : I → ℕ} {a b : I → F} {f : I → Prop} {e : I → ℕ} {i j k : I}

abbrev Trial (F : Type) := (Ids × Mem ℕ) × Mem F × Mem F

namespace Trial
variable (x : Trial F)
def find (x : Trial F) (p : ℕ → Bool) :=
  x.1.1.2 (largest (fun k => p (x.1.1.2 k)) (fun k => (x.1.2 (x.1.1.2 k):ℤ)) x.1.1.1)
def starts (i : ℕ) := decide (x.2.1 i ≠ 0 ∨ x.2.2 i ≠ 0)
def next (p i : ℕ) := decide (x.2.1 p * x.2.2 i - x.2.2 p * x.2.1 i ≠ 0)
def choose (x : Trial F) :=
  let l := find x (starts x)
  (l,find x (next x l))

variable {x} {f : I → Prop}

structure Stored (x : Trial F) (e : I → ℕ) (r : I → ℕ) (f : I → Prop) (a b : I → F) : Prop where
  has : ∃ i, f i
  listed : DNS.Stack.Lists x.1.1 ((univ.filter f).image e)
  rank : ∀ i, f i → x.1.2 (e i) = r i
  first : ∀ i, f i → x.2.1 (e i) = a i
  second : ∀ i, f i → x.2.2 (e i) = b i

variable (t : Stored x e r f a b)
include t
theorem finds (p : ℕ → Bool) (g : I → Prop) (u : ∀ i, f i → (p (e i) ↔ g i)) :
    ∃ i, f i ∧ find x p = e i ∧ ∀ k, f k → g k → g i ∧ r k ≤ r i := by
  let q := fun k => p (x.1.1.2 k)
  let w := fun k => (x.1.2 (x.1.1.2 k):ℤ)
  let l := largest q w x.1.1.1
  obtain ⟨j,z⟩ := t.has
  obtain ⟨m,y,_⟩ := t.listed.exists (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,z⟩,rfl⟩)
  have v : l < x.1.1.1 := (largest_bound _ _ _).elim id
    (fun a => lt_of_eq_of_lt a (Nat.zero_lt_of_lt y))
  obtain ⟨i,h,b⟩ := mem_image.mp (t.listed.get v)
  have h' := (mem_filter.mp h).2
  refine ⟨i,h',b.symm,fun k h₀ d => ?_⟩
  obtain ⟨m,y,z⟩ := t.listed.exists (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,h₀⟩,rfl⟩)
  have e : q m := by rw [show q m = p (x.1.1.2 m) from rfl,z]; exact (u k h₀).mpr d
  have r := largest_spec q w _ m y e
  change p (x.1.1.2 l) ∧ (x.1.2 (x.1.1.2 m):ℤ) ≤ x.1.2 (x.1.1.2 l) at r
  rw [← b,z,t.rank i h',t.rank k h₀] at r
  exact ⟨(u i h').mp r.1,by exact_mod_cast r.2⟩
end Trial
end NR15.Flag.Ordered.Pale
