import FastLDMI.Arms.TJ.Loom.Emit

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Loom

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {W : Site V K} {Q R : List (Site V K)} {z y : ℕ}
    {b : ℕ} {G : TF.Book V K b} {price : V → ℤ} {o : Extended.Reply V K}
    {U U' U'' : List (TF.Entry V K)} {e e' : TF.Entry V K}
    {P L M : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {tgt : Fin n → Finset V} {l : ℕ}
    {C : Board (Fin n) K} {J : List (Label (Fin n) K)} {T : List (Fin n × Fin n)}
open Shield

variable {N N' : List (Block V K)} {Z : Block V K}

variable [DecidableEq K]

def merge (d : Axis V) (D : Finset V) (m : V → V) (A : Site V K)
    (N : List (Block V K)) (C : Board (Fin n) K)
    (J : List (Label (Fin n) K)) (u : ℕ → Bool) :=
  Coat.finish d D m A (TF.joined (flat N) (standardOrder n) C J) u

def mount (N : List (Block V K)) :=
  startCost (flat N) + N.length*steps [.read,.read,.read,.write,.write,.jump]

inductive Weave (d : Axis V) (B : Matrix V V K) (A : Site V K) (D : Finset V)
    (m : V → V) (N : List (Block V K)) : Extended.Reply V K → ℕ → Prop
  | run {n J u k} :
      n = width (flat N) →
      Print (standardOrder n) (setup n B A (flat N)).result.1
        (setup n B A (flat N)).result.2 (openSet d A.zone D m N n).result J u k →
      Weave d B A D m N (merge d D m A N (setup n B A (flat N)).result.1 J u).result
        (mount N + (setup n B A (flat N)).time + (openSet d A.zone D m N n).time +
         k + (merge d D m A N (setup n B A (flat N)).result.1 J u).time)

theorem Weave.same {o' : Extended.Reply V K}
    (x : Weave d B A D m N o k) (y : Weave d B A D m N o' c) :
    o = o' ∧ k = c := by
  cases x with | run x a =>
    cases y with | run y b =>
      subst_vars
      obtain ⟨rfl,rfl,rfl⟩ := a.same b
      exact ⟨rfl,rfl⟩

theorem mount_bound (N : List (Block V K)) : mount N ≤ 50*(width (flat N)+1) := by
  have e : N.length ≤ width (flat N) := by
    induction N with
    | nil => exact le_rfl
    | cons Z N ih =>
      change N.length+1 ≤ Z.o.api.width+1 + width (flat N)
      omega
  have b := startCost_bound (flat N)
  unfold mount
  simp only [steps,List.length_cons,List.length_nil]
  omega

theorem weave (d : Axis V) (x : Input h B A D m)
    (z : Prepared h B A.zone D m c N Q)
    (e : Slice h B A.zone Q) (k : 2 < A.zone.card) :
    ∃ o t, Weave d B A D m N o t ∧ Coat.Ready d h B A D m o (c+150000120) ∧
      t ≤ (8*c+809000000)*A.zone.card^2 := by
  have y := z.width_eq e.march
  obtain ⟨P,v,w,rfl,a⟩ := Links.prepare z (n:=A.zone.card) (l:=0) (by rw [zero_add,y])
  have r := a.plan x k e
  obtain ⟨j,u,b,h⟩ := print_exists (r.grid.base r.ready r.slice r.active r.large).1
    (standardOrder _) _ (openSet d A.zone D m N A.zone.card).result
  obtain ⟨q,l⟩ := a.finish x r h
  refine ⟨_,_,.run y.symm h,q,?_⟩
  have t := mount_bound N
  rw [y] at t
  have t' := a.setup_bound (A:=A)
  have t'' := a.open_time (d:=d)
  have u : (A.zone.card+1)^2 ≤ 4*A.zone.card^2 := by nlinarith
  have w := Nat.mul_le_mul_left c u
  have i : 50*(A.zone.card+1) ≤ 100*A.zone.card^2 := by nlinarith
  unfold merge
  ring_nf at t t' t'' l u i w ⊢
  omega

end Loom

end
end FastLDMI.Arms.TJ
