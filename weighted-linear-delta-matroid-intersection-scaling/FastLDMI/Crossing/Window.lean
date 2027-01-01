import FastLDMI.Crossing.Point

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}


open Harvest
variable {m : Node k V → Node k V} {w : Unroll.Path P U s}

/-- A time slice of the ancestor chain of i. The interval is half-open
in the event order. Events disjoint from this chain may be interleaved. -/
def window (s : Fin k → Event V K) (i : V) (l h : ℕ) :=
  univ.filter fun a => l ≤ a.val ∧ a.val < h ∧ i ∈ (s a).scope

def overlap (s : Fin k → Event V K) (i : V) (p : ℤ) (A : Finset (Fin k)) :=
  A.filter fun a => start s i a ≤ p ∧ p ≤ start s i a + 2*(s a).len

theorem hits_sum (A : Finset (Fin k)) (p : ℤ) :
    ∑ a ∈ A, hits s i p a = ((overlap s i p A).card:ℤ) := by
  rw [overlap]
  unfold hits Repair.covers
  rw [← sum_filter]; simp

theorem step_sum (f : Fin k → ℤ) (l h : ℕ) (b : Fin k) (d : b.val = h) (t : l ≤ h) :
    (∑ a : Fin k, if l ≤ a.val ∧ a.val < h+1 then f a else 0) =
    (∑ a : Fin k, if l ≤ a.val ∧ a.val < h then f a else 0) + f b := by
  have u (a : Fin k) :
      (if l ≤ a.val ∧ a.val < h+1 then f a else 0) =
      (if l ≤ a.val ∧ a.val < h then f a else 0) + if a = b then f a else 0 := by
    by_cases v : a = b
    · subst a; simp [d,t]
    rw [if_neg v,add_zero]
    have : a.val ≠ h := by rw [← d]; exact Fin.val_ne_of_ne v
    simp only [show a.val < h+1 ↔ a.val < h by omega]
  simp only [u,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

theorem interval_sum (l h : ℕ) (t : l ≤ h) (e : h ≤ k) (f : Fin k → ℤ)
    (g : Fin (k+1) → ℤ) (d : ∀ a : Fin k, l ≤ a.val → a.val < h → f a ≤ g a.succ - g a.castSucc) :
    (∑ a : Fin k, if l ≤ a.val ∧ a.val < h then f a else 0) ≤
      g ⟨h,by omega⟩ - g ⟨l,by omega⟩ := by
  induction h,t using Nat.le_induction with
  | base =>
    rw [sum_eq_zero,sub_self]
    intro a _
    exact if_neg (by omega)
  | succ h t ih =>
    let b : Fin k := ⟨h,e⟩
    rw [step_sum f l h b rfl t]
    have u := ih (by omega) (fun a x y => d a x (by omega))
    have v := d b t (Nat.lt_succ_self _)
    exact (add_le_add u v).trans (by change g b.castSucc - g _ + (g b.succ - g b.castSucc) ≤ g b.succ - g _; omega)


end
end FastLDMI.Crossing
