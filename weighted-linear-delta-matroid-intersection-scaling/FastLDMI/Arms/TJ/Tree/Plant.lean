import FastLDMI.Arms.TJ.Tree.Base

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

mutual

inductive Plant (d : Axis V) (h : V → V) (B : Matrix V V K) (b : ℕ)
    (D : Finset V) (m : V → V) : Site V K → Extended.Reply V K → ℕ → Prop
  | base {A} : A.zone.card ≤ 2 →
      Plant d h B b D m A (Tree.base d A D m).result (inspect+(Tree.base d A D m).time)
  | branch {A P N o x y z} : 2 < A.zone.card →
      Seed.Split d h B b A.zone D P x →
      Forest d h B b D m P N y →
      Loom.Weave d B A D m N o z →
      Plant d h B b D m A o (inspect+x+y+z)

inductive Forest (d : Axis V) (h : V → V) (B : Matrix V V K) (b : ℕ)
    (D : Finset V) (m : V → V) :
    List (Site V K) → List (Block V K) → ℕ → Prop
  | nil : Forest d h B b D m [] [] (steps [.read,.jump,.write])
  | cons {A o P N x y} :
      Plant d h B b D m A o x →
      Forest d h B b D m P N y →
      Forest d h B b D m (A::P) (⟨A.zone,o⟩::N)
        (steps [.read,.jump,.read,.jump,.read,.read,.read,.write,.write,.write,.write]+x+y)

end

theorem Plant.same (x : Plant d h B b D m A o n) (y : Plant d h B b D m A o' k) :
    o = o' ∧ n = k := by
  refine Plant.rec
    (motive_1 := fun A o n _ => ∀ o' k, Plant d h B b D m A o' k → o = o' ∧ n = k)
    (motive_2 := fun P N n _ => ∀ N' k, Forest d h B b D m P N' k → N = N' ∧ n = k)
    ?_ ?_ ?_ ?_ x o' k y
  · intro A e _ _ y
    cases y with
    | base => exact ⟨rfl,rfl⟩
    | branch w => exact (w.not_ge e).elim
  · intro A P N o x y z e a _ t ih _ _ w
    cases w with
    | base g => exact (e.not_ge g).elim
    | branch _ v u r =>
      obtain ⟨rfl,rfl⟩ := a.same v
      obtain ⟨rfl,rfl⟩ := ih _ _ u
      obtain ⟨rfl,rfl⟩ := t.same r
      exact ⟨rfl,rfl⟩
  · intro _ _ w;cases w;exact ⟨rfl,rfl⟩
  intro A o P N x y _ _ ih jh _ _ w
  cases w with
  | cons a b =>
    obtain ⟨rfl,rfl⟩ := ih _ _ a
    obtain ⟨rfl,rfl⟩ := jh _ _ b
    exact ⟨rfl,rfl⟩

theorem Forest.same (x : Forest d h B b D m P N n) (y : Forest d h B b D m P N' k) :
    N = N' ∧ n = k := by
  induction P generalizing N n N' k with
  | nil => cases x;cases y;exact ⟨rfl,rfl⟩
  | cons A P ih =>
    cases x with | cons x a =>
      cases y with | cons y b =>
        obtain ⟨rfl,rfl⟩ := x.same y
        obtain ⟨rfl,rfl⟩ := ih a b
        exact ⟨rfl,rfl⟩

end Tree

end
end FastLDMI.Arms.TJ
