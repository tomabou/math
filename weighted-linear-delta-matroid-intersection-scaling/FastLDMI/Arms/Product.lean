import FastLDMI.Arms.Flag

/-! # Product of the local flags

Any successful actual enlargement lifts to a successful virtual
enlargement. The extension remains strict in every changed child.
No enumeration or scalar-test computation is part of this implication.
-/
open Finset
namespace FastLDMI.Arms

abbrev Flags {G : Type} (D X J : G → Type) := ∀ i, Flag (D i) (X i) (J i)
abbrev Offers {G : Type} (D X : G → Type) := ∀ i, Finset (D i) → X i → Prop

variable {G : Type} {D X J R : G → Type}
    {test : ∀ i, X i → R i → Prop} {pass : (∀ i, X i) → Prop}

def Real (offer : Offers D X) (pass : (∀ i, X i) → Prop)
    (d : ∀ i, Finset (D i)) :=
  ∃ x, pass x ∧ ∀ i, offer i (d i) (x i)

namespace Flags
variable (F : Flags D X J)

def virtual (j : ∀ i, J i) := images (fun i => (F i).arm) j
def supports (j : ∀ i, J i) (i : G) := (F i).support (j i)
def ge (j k : ∀ i, J i) := ∀ i, (F i).permits (j i) (k i)

def maxAt (pass : (∀ i, X i) → Prop) (j : ∀ i, J i) :=
  ∀ k, F.ge j k → pass (F.virtual k) → k = j

def Exact (test : ∀ i, X i → R i → Prop) (offer : Offers D X) :=
  ∀ i, (F i).Exact (test i) (offer i)

variable [Fintype G] {F} {offer : Offers D X}
    {d : ∀ i, Finset (D i)} {j : ∀ i, J i}
    (h : F.Exact test offer) (c : Context test pass)
include h c

theorem Exact.lift (y : Real offer pass d) :
    ∃ k, pass (F.virtual k) := by
  obtain ⟨p,a,m⟩ := y
  obtain ⟨k,ok,_⟩ := c.convert a (fun i => (F i).arm) (fun _ _ => True) (by
    intro i r t
    obtain ⟨u,w⟩ := (h i).covers _ _ (m i) _ t
    exact ⟨u,True.intro,w⟩)
  exact ⟨k,ok⟩

theorem Exact.expand (y : Real offer pass d)
    (sub : ∀ i, F.supports j i ⊆ d i) :
    ∃ k, pass (F.virtual k) ∧ F.ge j k ∧ ∀ i, k i = j i → d i = F.supports j i := by
  obtain ⟨p,a,m⟩ := y
  obtain ⟨k,ok,b⟩ := c.convert a (fun i => (F i).arm)
      (fun i u => (F i).permits (j i) u ∧ (u = j i → d i = F.supports j i)) (by
    intro i r t
    by_cases e : d i = F.supports j i
    · obtain ⟨u,l,g⟩ := (h i).next (sub i) (m i) t
      exact ⟨u,⟨l,fun _ => e⟩,g⟩
    have ss : F.supports j i ⊂ d i :=
      ⟨sub i,fun n => e (Subset.antisymm n (sub i))⟩
    obtain ⟨u,l,g⟩ := (h i).strict (j i) _ _ ss (m i) r t
    have ne : u ≠ j i := fun b => (F i).improves_irrefl (j i) (b ▸ l)
    exact ⟨u,⟨.inr l,fun b => (ne b).elim⟩,g⟩)
  exact ⟨k,ok,fun i => (b i).1,fun i => (b i).2⟩

theorem Exact.maximal (m : F.maxAt pass j) (y : Real offer pass d)
    (sub : ∀ i, F.supports j i ⊆ d i) : d = F.supports j := by
  obtain ⟨k,a,g,e⟩ := h.expand c y sub
  have eq := m k g a
  exact funext fun i => e i (congrFun eq _)

theorem Exact.realize [∀ i, Fintype (J i)] (a : pass (F.virtual j)) :
    ∃ k, F.ge j k ∧ Real offer pass (F.supports k) := by
  obtain ⟨q,b,s⟩ := c.replace a (fun i x =>
      ∃ u, (F i).permits (j i) u ∧ offer i ((F i).support u) x) (by
    intro i r p
    obtain ⟨u,x,t,g,w⟩ := (h i).from_arm (i := j i) p
    exact ⟨x,⟨u,t,g⟩,w⟩)
  choose k ge o using s
  exact ⟨k,ge,q,b,o⟩

theorem Exact.exists_iff [∀ i, Fintype (J i)] :
    (∃ d, Real offer pass d) ↔ ∃ k, pass (F.virtual k) := by
  constructor
  · rintro ⟨_,m⟩; exact h.lift c m
  rintro ⟨_,ok⟩
  obtain ⟨_,_,a⟩ := h.realize c ok
  exact ⟨_,a⟩

end Flags
end FastLDMI.Arms
