import FastLDMI.Arms.TJ.Tree.Twig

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

open Coordinates
variable [DecidableEq K]

def second (d : Axis V) (A : Site V K) :=
  let l := order d A.zone
  let x := (l[0]?).getD A.pivot
  if x = A.pivot then (l[1]?).getD A.pivot else x

theorem small (d : Axis V) (x : Input h B A D m) (n : A.zone.card ≤ 2) :
    Small h B A (second d A) := by
  have u : (order d A.zone).length = 2 := by
    rw [length_order,tiny_size x.active x.clean n]
  obtain ⟨i,j,e⟩ := List.length_eq_two.mp u
  have r : A.zone = {i,j} := by
    nth_rw 1 [← order_set d A.zone]
    simp [e]
  have k : i ≠ j := by simpa [e] using order_nodup d A.zone
  have m : A.pivot = i ∨ A.pivot = j := by simpa [r] using x.active.mem
  have s : second d A = if i = A.pivot then j else i := by simp [second,e]
  rw [s]
  rcases m with eq|eq
  · rw [if_pos eq.symm]
    exact ⟨x.clean,x.active,by rw [eq,r],by rw [eq];exact k.symm⟩
  rw [if_neg (by rw [eq];exact k)]
  exact ⟨x.clean,x.active,by rw [eq,r,pair_comm],by rw [eq];exact k⟩

def base (d : Axis V) (A : Site V K) (D : Finset V) (m : V → V) :
    Measured (Extended.Reply V K) :=
  let i := second d A
  let z := Coat.finish d D m A (leaf A i) (singleton D m A i)
  ⟨z.result,steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.jump,.read,.read,.jump,.read,.read,.jump,.write,.write,
      .read,.read,.jump,.read,.read,.jump,.write,.write,.write,.read,
      .read,.write,.write] + z.time⟩

theorem base_spec (d : Axis V) (x : Input h B A D m) (n : A.zone.card ≤ 2) :
    Coat.Ready d h B A D m (base d A D m).result 220 ∧
    (base d A D m).time ≤ 1000*A.zone.card^2 := by
  have y := small d x n
  have g : TF.Unique (leaf A (second d A)) := by
    rintro _ _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  obtain ⟨a,t⟩ := Coat.finish_spec d x (single x y) g
  refine ⟨a,?_⟩
  rw [y.size] at t ⊢
  simp only [base,steps,List.length_cons,List.length_nil]
  omega

end Tree

end
end FastLDMI.Arms.TJ
