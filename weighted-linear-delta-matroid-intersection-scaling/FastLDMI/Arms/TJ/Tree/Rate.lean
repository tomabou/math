import FastLDMI.Arms.TJ.Tree.Plant

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Tree

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {N N' : List (Loom.Block V K)} {o o' : Extended.Reply V K}
    {P L : List (Site V K)} {b z : ℕ}
open Shield Loom

variable [DecidableEq K]

def port (k : ℕ) := 150000120*(k+1)

def work (b k : ℕ) := (Seed.budget b+2000000000)*(k+1)^2

def job (d : Axis V) (h : V → V) (B : Matrix V V K)
    (b : ℕ) (D : Finset V) (m : V → V) (k : ℕ) (A : Site V K) :=
  ∃ o n, Plant d h B b D m A o n ∧ Coat.Ready d h B A D m o (port k) ∧
    n ≤ work b k*A.zone.card^2

theorem woods (a : March h B t P ∅) (w : t ⊆ s)
    (u : ∀ X ∈ P, Seed.Child h B s D m X)
    (v : ∀ X ∈ P, job d h B b D m k X) :
    ∃ N n, Forest d h B b D m P N n ∧
      Prepared h B s D m (port k) N (P.map (turns (Coat.pivot d D))) ∧
      n ≤ work b k*t.card^2 + 11*t.card + 3 := by
  induction P generalizing t with
  | nil => exact ⟨_,_,.nil,.nil,Nat.le_add_left _ _⟩
  | cons A P ih =>
    obtain ⟨t,y,rfl,e,r⟩ := a.step
    obtain ⟨N,n,g,l,x⟩ := ih r (subset_trans subset_union_right w)
      (fun X m => u _ (.tail _ m)) (fun X m => v _ (.tail _ m))
    obtain ⟨o,j,a,c,p⟩ := v _ (.head _)
    obtain ⟨i,F,q⟩ := part (subset_trans subset_union_left w) (u _ (.head _)) c
    have k := card_pos.mpr (show A.zone.Nonempty from ⟨_,y.mem⟩)
    refine ⟨_,_,.cons a g,.cons q l,?_⟩
    rw [card_union_of_disjoint e.disjoint]
    simp only [steps,List.length_cons,List.length_nil]
    ring_nf at p x ⊢
    omega

theorem rate_bound {x y z : ℕ} (a : 2 < n) (q : x ≤ Seed.budget b*n^2+13)
    (r : y ≤ work b k*n^2 + 11*n + 3) (p : z ≤ (8*port k+809000000)*n^2) :
    inspect+x+y+z ≤ work b (k+1)*n^2 := by
  have y : 11*n+23 ≤ 20*n^2 := by nlinarith
  unfold work at r ⊢
  unfold port at p
  rw [show inspect = 7 by rfl]
  ring_nf at r p ⊢
  omega

end Tree

end
end FastLDMI.Arms.TJ
