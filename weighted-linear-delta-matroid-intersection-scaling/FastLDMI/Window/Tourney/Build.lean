import FastLDMI.Window.Tourney.Rows

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Tourney
open MM (Result)
open Arms.Dag (steps)
variable {V : Type} [DecidableEq V]
  {A B C : Finset (V × V)} {q : V → ℤ} {i j k : V}
  {s t : List V} {r h : V × V} {a b n d : ℕ}
  {u l : ℤ} {z : Option (V × V)} {g : V → V → Result ℤ}
variable {x y : Heap V}

variable {s₀ t₀ : List V}

def seed : List (V × List V) → Heap V
  | (j,s)::_ => .row j s
  | [] => .empty

def build (g : V → V → Result ℤ) : ℕ → ℕ → List (V × List V) → Result (Heap V)
  | 0,_,_ => ⟨.empty,steps [.read,.jump,.write]⟩
  | k+1,n,w =>
    if n < 2 then ⟨seed w,steps [
      .read,.jump,.read,.jump,.read,.jump,.read,.write,.write,.write]⟩
    else
      let h := DTree.Match.cutAt (n/2) w
      let a := build g k (n/2) h.value.1
      let b := build g k (n-n/2) h.value.2
      let y := join g a.value b.value
      ⟨y.value,h.cost+a.cost+b.cost+y.cost+
        steps [
          .read,.jump,.read,.jump,.read,.read,.read,.read,.read,.add,
          .read,.read,.read,.read,.add,.read,.read,.read,.add,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩

theorem start (v : s.Nodup) (w : ∀ j ∈ t, Ordered g j s) (u₁ : t.length < 2)
    (d : ℕ) : Fit g d (pile q s t) (seed (rows q s t)) := by
  cases t with
  | nil =>
    have u : pile q s [] = ∅ := by ext; simp [present]
    rw [u]
    exact .empty
  | cons j l =>
    have y : l = [] := by simp at u₁;exact List.length_eq_zero_iff.mp (by omega)
    subst l
    rw [oneRow]
    exact .row (v.filter _) (List.Pairwise.filter _ (w j (by simp)))

theorem separate (q : V → ℤ) (s : List V) (n : ℕ) (p : t.Nodup) :
    Disjoint (pile q s (t.take n)) (pile q s (t.drop n)) := by
  apply Finset.disjoint_left.mpr
  intro r h u
  exact (List.disjoint_take_drop p (le_refl n)) (present.mp h).2.1 (present.mp u).2.1

theorem whole (q : V → ℤ) (s t : List V) (n : ℕ) :
    pile q s (t.take n) ∪ pile q s (t.drop n) = pile q s t := by
  ext r;rw [mem_union,present,present,present]
  have y : r.2 ∈ t ↔ r.2 ∈ t.take n ∨ r.2 ∈ t.drop n := by
    rw [← List.mem_append,List.take_append_drop]
  tauto

theorem charges {k w r z : ℕ} (a : k ≤ 6+14*(n/2))
    (e : w ≤ 10+200*d*(n/2)) (f : r ≤ 10+200*d*(n-n/2))
    (p : z ≤ 230) (h : 2 ≤ n) :
    k+w+r+z+50 ≤ 10+200*(d+1)*n := by
  have y := Nat.mul_sub (200*d) n (n/2)
  rw [y] at f
  have t := Nat.mul_le_mul_left (200*d) (Nat.div_le_self n 2)
  rw [show 200*(d+1)*n = 200*d*n+200*n by ring]
  omega

end Tourney

end
end FastLDMI.Gliding
