import FastLDMI.Gale.Inspect

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f : V → K} {n m b : ℕ}
open Arms.Coordinates
open Dag Scalar Scan Arms.ScanView
variable {D : Scan.Data V K} {T : Scan.State V K} {x : V → K} {d : Axis V}
    {H : Finset V} {l r : List V} {p : V} {P : List (Site V K)}


def MapOK (h : V → V) (B : Matrix V V K) (s : Finset V) (f : V → K)
    (P : List (Site V K)) (t : Finset V) :=
  ∃ (I : Type) (F : I → Site V K) (U : Finset I), View h B s f F U ∧
    Gale.Ordered h B s F U P t

variable [DecidableEq K]
/-- Execute a localized one-source scan and record the topological
order of its components. The calls are deterministic even if the
source fails to span the requested subspace. -/
inductive Run (d : Axis V) (l r : List V) (h : V → V) (B : Matrix V V K)
    (s : Finset V) (f : V → K) : List (Site V K) → Finset V → ℕ → Prop
  | run {P k} :
      Arrange B (display d l r s ⟨h,B,f⟩).result.F P k →
      Run d l r h B s f P (display d l r s ⟨h,B,f⟩).result.rest
        ((display d l r s ⟨h,B,f⟩).time + k +
        steps [.read,.read,.read,.read,.read,.read,.write,.write,.write,.jump,
          .read,.read,.read,.jump,.read,.write,.write])

theorem run (d : Axis V) (l r : List V) (h : V → V) (B : Matrix V V K)
    (s : Finset V) (f : V → K) :
    ∃ P t m, Run d l r h B s f P t m := by
  obtain ⟨_,_,z⟩ := arrange B (display d l r s ⟨h,B,f⟩).result.F
  exact ⟨_,_,_,.run z⟩

theorem Run.same {Q : List (Site V K)} (z : Run d l r h B s f P t m)
    (y : Run d l r h B s f Q u n) : P = Q ∧ t = u ∧ m = n := by
  cases z with
  | run a =>
    cases y with
    | run b =>
      obtain ⟨rfl,rfl⟩ := a.same b
      exact ⟨rfl,rfl,rfl⟩

theorem bound {a i j p : ℕ} (x : n ≤ b+1) (y : b ≤ a) (u : p ≤ a)
    (e : i ≤ 54000*(a+1)*(b+1)) (r : j ≤ 150*(n+1)*(p+n+1)) :
    i+j+17 ≤ 55000*(a+1)*(b+1) := by
  have w : (n+1)*(p+n+1) ≤ (2*(b+1))*(2*(a+1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem Run.correct (z : Run d l r h B s f P t m) (w : SetUp h B s f H l r) :
    MapOK h B s f P t ∧ m ≤ 55000*(d.len+1)*(r.length+1) := by
  cases z with
  | run e =>
    obtain ⟨⟨v,g⟩,x,c⟩ := display_ok (D := ⟨h,B,f⟩) d w
    obtain ⟨y,b⟩ := e.correct v g
    have q := (Spoke.sizes w.lists d).2.2
    exact ⟨⟨_,_,_,v,y⟩,bound x (by omega) (by rw [d.length_eq];exact card_le_univ _) c b⟩


end
end FastLDMI.Gale
