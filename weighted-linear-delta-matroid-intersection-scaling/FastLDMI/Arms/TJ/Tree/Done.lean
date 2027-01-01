import FastLDMI.Arms.TJ.Tree.Rate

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

theorem small_job (d : Axis V) (x : Input h B A D m) (n : A.zone.card ≤ 2) :
    job d h B b D m k A := by
  obtain ⟨w,y⟩ := base_spec d x n
  refine ⟨_,_,.base n,w.increase (by unfold port;omega),?_⟩
  rw [show inspect = 7 by rfl]
  rw [tiny_size x.active x.clean n] at y ⊢
  unfold work
  ring_nf
  omega

theorem turn (a : Slice h B s P) (w : ∀ X ∈ P, Seed.Child h B s D m X) :
    Slice h B s (P.map (turns (Coat.pivot d D))) :=
  turn_slice a _ (fun X m => (Coat.pivot_ok (w X m).input d).1)

theorem done (d : Axis V) (x : Input h B A D m)
    (w : A.zone.card ≤ 2^k) (y : k ≤ b) :
    job d h B b D m k A := by
  induction k generalizing A with
  | zero =>
    rw [pow_zero] at w
    exact small_job d x (by omega)
  | succ k ih =>
    by_cases n : A.zone.card ≤ 2
    · exact small_job d x n
    have n := lt_of_not_ge n
    have a := w.trans (Nat.pow_le_pow_right (by decide) y)
    obtain ⟨P,t,g,z,u,v⟩ := Seed.split d x.clean x.sparse a
    have j : ∀ X ∈ P, job d h B b D m k X := by
      intro X h
      have p := z.small n h
      rw [pow_succ] at w
      exact ih (u _ h).input (by omega) (by omega)
    obtain ⟨N,l,p,w,h⟩ := woods z.march Subset.rfl u j
    obtain ⟨o,i,q,e,f⟩ := weave d x w (turn z u) n
    exact ⟨_,_,.branch n g p q,e.increase (by unfold port;omega),rate_bound n v h f⟩

end Tree

end
end FastLDMI.Arms.TJ
