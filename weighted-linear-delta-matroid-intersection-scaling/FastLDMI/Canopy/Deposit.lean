import FastLDMI.Canopy.Budget
import FastLDMI.Canopy.Close
import FastLDMI.Numeric.Entry.Canopy

/-! # One matrix slot per ordered pair at the stage where it is read -/
open Sum Finset LDMI
namespace FastLDMI.Harvest
open Numeric Numeric.Entry Unroll Arbor
variable {T I K W : Type} [DecidableEq T] [DecidableEq I] [DecidableEq W] {k : ℕ}
  [Fintype T] [Fintype I] [Field K] {S : Chart T I K} {U : Finset (Axes T I)}
  {s : Fin k → Event (Axes T I) K} (d : Slot W k) (w : Unroll.Path (plant S) U s)
  {i j : I ⊕ I} {a : Fin k} {t : ℕ}

def deposit (d : Slot W k) (s : Fin k → Event (Axes T I) K)
    (m : Fin (k+1) → Axes T I → Axes T I)
    (Y : Stripe (Axes T I) K) (B : Matrix (Axes T I) (Axes T I) K) :
    Mat (Axes W I) K := fun x y =>
  match owner d s x,owner d s y with
  | some i,some j =>
    let n := meet m (inr i) (inr j)
    if ptr d s n.val i = x ∧ ptr d s n.val j = y then gate s Y B n (inr i) (inr j) else 0
  | _,_ => 0

abbrev stage (i j : I ⊕ I) := atTime w (inr i) (inr j)
abbrev bill (B : Matrix (Axes T I) (Axes T I) K) := deposit d s (groups w) (w.x 0) B
abbrev finished (B : Matrix (Axes T I) (Axes T I) K) := roof d w (bill d w B)

theorem ordinary (S : Chart T I K) (i : I ⊕ I) : (plant S).mate (inr i) ≠ inr i := by
  cases i <;> simp [plant,mate]

namespace Closed
variable {w} {B : Matrix (Axes T I) (Axes T I) K} (v : Closed w B)
  {x y : Axes W I}
include v

theorem entry {n : Fin (k+1)} (u : stage w i j = n) :
    bill d w B (ptr d s n.val i) (ptr d s n.val j) =
      transformed w n.val (inr i) (inr j) := by
  unfold bill deposit
  change meet (groups w) _ _ = _ at u
  simp only [own,u,↓reduceIte,and_self]
  exact (v.saved u (ordinary S i)).1

omit v in
theorem represented (r : bill d w B x y ≠ 0) :
    ∃ (i j : I ⊕ I) (n : Fin (k+1)), stage w i j = n ∧
      ptr d s n.val i = x ∧ ptr d s n.val j = y := by
  unfold bill deposit at r
  split at r
  next i j _ _ =>
    dsimp only at r
    split at r
    next u => exact ⟨i,j,_,rfl,u⟩
    exact (r rfl).elim
  exact (r rfl).elim

theorem opposite (r : bill d w B x y ≠ 0) : bill d w B x y = -bill d w B y x := by
  obtain ⟨i,j,n,l,rfl,rfl⟩ := represented d r
  have u : stage w j i = n := (symmetric (groups w) _ _).trans l
  rw [v.entry d l,v.entry d u]
  exact (alt_transform w v.alt n).skew _ _

theorem alternating : Alt (bill d w B) := by
  constructor
  · intro x; by_contra u
    obtain ⟨i,j,n,l,rfl,r⟩ := represented d u
    have h : j = i := ptr_inj d s n r
    subst j
    exact u ((v.entry d l).trans ((alt_transform w v.alt n).diag _))
  intro x y
  by_cases u : bill d w B x y = 0
  · by_cases h : bill d w B y x = 0
    · rw [u,h,neg_zero]
    rw [v.opposite d h,neg_neg]
  exact v.opposite d u

theorem feasible : (finished d w B).Local := by
  refine ⟨(right d w).layout,placed d w _,v.alternating d,parity d w _,?_,branch_pay d w _⟩
  intro x y z
  obtain ⟨i,j,n,l,rfl,rfl⟩ := represented d z
  have p := (v.saved l (ordinary S i)).2 (fun b => z ((v.entry d l).trans b))
  by_cases r : n.val = k
  · rw [r] at p ⊢
    exact final_cost d w _ i j p
  exact join_cost d w _ n.val (Nat.le_of_lt_succ n.isLt) i j (common d l r) p

end Closed
end FastLDMI.Harvest
