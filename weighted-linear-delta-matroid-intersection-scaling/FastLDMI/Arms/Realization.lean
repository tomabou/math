import FastLDMI.Arms.Product

/-! # Restoring the witnesses of a maximal virtual selection

For every probe, one can either restore the prescribed local witness
or move to a higher arm. A simultaneous restoration that would need
a higher arm lifts to a strict virtual extension. This proves that the
prescribed witnesses themselves work, without any tie-dependent search.
-/
open Finset
namespace FastLDMI.Arms.Flags

variable {G : Type} [Fintype G] {D X J R : G → Type}
    {test : ∀ i, X i → R i → Prop} {pass : (∀ i, X i) → Prop}
    {F : Flags D X J} {offer : Offers D X}
    {j : ∀ i, J i} {x : ∀ i, X i}
    (h : F.Exact test offer) (c : Context test pass)
include h c

theorem Exact.recover (a : pass (F.virtual j)) (m : F.maxAt pass j)
    (w : ∀ i, offer i (F.supports j i) (x i)) : pass x := by
  obtain ⟨p,b,u⟩ := c.replace a (fun i y =>
      y = x i ∨ ∃ k, (F i).improves (j i) k ∧ y = (F i).arm k) (by
    intro i r t
    by_cases hi : (F i).higher (test i) (j i) r
    · obtain ⟨k,s,v⟩ := hi
      exact ⟨_,.inr ⟨k,s,rfl⟩,v⟩
    exact ⟨_,.inl rfl,((h i).leading (j i) (x i) (w i) r hi).mpr t⟩)
  obtain ⟨k,ok,e⟩ := c.convert b (fun i => (F i).arm)
      (fun i v => (F i).permits (j i) v ∧ (v = j i → p i = x i)) (by
    intro i r t
    rcases u i with eq | ⟨v,s,eq⟩
    · rw [eq] at t
      obtain ⟨l,g,v⟩ := (h i).next (i := j i) Subset.rfl (w i) t
      exact ⟨l,⟨g,fun _ => eq⟩,v⟩
    have ne : v ≠ j i := fun b => (F i).improves_irrefl _ (b ▸ s)
    exact ⟨v,⟨.inr s,fun y => (ne y).elim⟩,by rw [eq] at t; exact t⟩)
  have same := m k (fun i => (e i).1) ok
  have eq : p = x := funext fun i => (e i).2 (congrFun same i)
  exact eq ▸ b

theorem Exact.saturated (a : pass (F.virtual j)) (m : F.maxAt pass j) :
    Real offer pass (F.supports j) ∧
    ∀ d, Real offer pass d → (∀ i, F.supports j i ⊆ d i) → d = F.supports j := by
  choose y u using fun i => (h i).exists_arm (j i)
  exact ⟨⟨y,h.recover c a m u,u⟩,fun _ b sub => h.maximal c m b sub⟩

end FastLDMI.Arms.Flags
