import GMP.Queries.Stack.Borrow

/-!
# A multiset budget for a batch of cuts

Every occurrence is charged, including a repeated channel and
threshold. The proof applies to any order of the array.
-/

namespace GMP.Queries.Stack

open GMP.Cost GMP.Structures.Mutations Keys.Index
open Anchor (Item Node Guide Active Threshold Fuel)

abbrev Batch := Multiset Threshold

def load (s : Batch) (c : ℕ) := (s.map Prod.fst).count c

def Fits (C : ℕ) (u : Fuel) (s : Batch) :=
  (∀ r ∈ s, r.1 < C) ∧ ∀ c < C, load s c ≤ u c

def adjust (g : Guide A d) (s : Batch) : Guide A d :=
  {g with cuts := fun c q => g.cuts c q ∨ (c,q) ∈ s, fuel := fun c => g.fuel c - load s c}

variable {A S Y : Type} {a d k b u c q C : ℕ} {E : Bridge.Config}
  {t : Anchor.Test a d A Y} {R : Cache (Item A) S} {g : Guide A d}
  {s : Node a d A S} {x : Multiset (Row (Item A))}
  {r : Batch} {v : Fuel}

@[simp] theorem empty (g : Guide A d) : adjust g 0 = g := by
  simp [adjust,load]

theorem load_next (r : Batch) (c q j : ℕ) :
    load (r+{(c,q)}) j = load r j + (if j = c then 1 else 0) := by
  simp [load,Multiset.count_add,Multiset.count_singleton]

theorem adjust_next (g : Guide A d) (r : Batch) (c q : ℕ) :
    adjust g (r+{(c,q)}) = (adjust g r).insert c q (adjust g (r+{(c,q)})).fuel := by
  unfold Guide.insert adjust Anchor.extra
  simp only [Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq,or_assoc]

theorem Fits.prior (h : Fits C v (r+{(c,q)})) : Fits C v r := by
  refine ⟨fun p hp => h.1 _ (Multiset.mem_add.mpr (.inl hp)),?_⟩
  intro i hi
  have u := h.2 i hi
  rw [load_next] at u
  omega

theorem Fits.spends (h : Fits g.C g.fuel (r+{(c,q)})) :
    Anchor.Spends (adjust g r).fuel (adjust g (r+{(c,q)})).fuel g.C c := by
  have hc : c < g.C := h.1 (c,q) (by simp)
  refine ⟨hc,?_⟩
  intro i hi
  have z := h.2 i hi
  by_cases e : i = c <;> simp [adjust,load_next,e] at z ⊢
  omega

structure Changes (g h : Guide A d) : Prop where
  channels : h.C = g.C
  span : h.L = g.L
  blocks : h.H = g.H
  past : h.K = g.K
  template : h.seed = g.seed
  fewer : ∀ i j, h.cuts i j → g.cuts i j
  remain : ∀ i < g.C, h.fuel i ≤ g.fuel i

theorem Changes.refl (g : Guide A d) : Changes g g :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ h => h,fun _ _ => le_rfl⟩

theorem Changes.apply {h : Guide A d} (v : Changes g h) (ok : Active E t g b u R s x k) :
    ∃ i ≤ k, Active E t h b u R s x i := by
  obtain ⟨e,f,r,V,j,m,l,sub,cv,live,rfl⟩ := ok
  have time : Anchor.charge s.1.2.1 g.C g.L g.H h.fuel b ≤
      Anchor.charge s.1.2.1 g.C g.L g.H g.fuel b := by
    exact Finset.sum_le_sum (fun i hi =>
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (v.remain i (Finset.mem_range.mp hi))))
  simp only [Active,Guide.scale,Guide.permits,v.channels,v.span,v.blocks,v.past,v.template]
  exact ⟨_,Nat.add_le_add_left time j,e,f,r,V,j,m,l,sub,fun i j a => cv i j (v.fewer i j a),
    live,rfl⟩

end GMP.Queries.Stack
