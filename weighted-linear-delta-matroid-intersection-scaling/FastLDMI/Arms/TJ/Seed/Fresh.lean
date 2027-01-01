import FastLDMI.Arms.TJ.Seed.Clean

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Seed

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {X : Site V K} {L P R : List (Site V K)} {u v b : Finset V}
    {i j : V} {Q : V → ℤ}
open Shield

variable [DecidableEq K]

def charge (d : Axis V) (B : Matrix V V K) (s D : Finset V) :
    List (Site V K) → ℕ
  | [] => steps [.read,.jump,.write]
  | X::L => steps [.read,.jump,.read,.write,.write,.write] +
    (normalize d B s D X).time + charge d B s D L

theorem charge_le (z : March h B t L ∅) :
    charge d B s D L ≤ 90*(s.card+1)*t.card+3 := by
  induction L generalizing t with
  | nil => exact Nat.le_add_left 3 _
  | cons X L ih =>
    obtain ⟨u,a,rfl,c,p⟩ := z.step
    have v := card_pos.mpr (show X.zone.Nonempty from ⟨_,a.mem⟩)
    have t := ih p
    have l := normalize_time (X:=X) (B:=B) (d:=d) (s:=s) (D:=D)
    rw [charge,card_union_of_disjoint c.disjoint]
    have q := Nat.mul_le_mul_left s.card v
    simp only [steps,List.length_cons,List.length_nil]
    ring_nf at t l q ⊢
    omega

inductive Split (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ) (s D : Finset V) :
    List (Site V K) → ℕ → Prop
  | run {P n} : DNS.Fresh d h B k s P n →
    Split d h B k s D (cleaned d B s D P) (n + charge d B s D P)

theorem Split.same (a : Split d h B k s D P n) (b : Split d h B k s D L c) :
    P = L ∧ n = c := by
  cases a with | run a =>
    cases b with | run b =>
      obtain ⟨rfl,rfl⟩ := a.same b
      exact ⟨rfl,rfl⟩

def budget (k : ℕ) := 7*DNS.rate k+200

theorem split (d : Axis V) (x : Clean h B s) (w : Sparse h B s D m)
    (t : s.card ≤ 2^k) :
    ∃ L n, Split d h B k s D L n ∧ Slice h B s L ∧ (∀ X ∈ L, Child h B s D m X) ∧
      n ≤ budget k*s.card^2+13 := by
  obtain ⟨P,n,r,u,l⟩ := DNS.fresh d x t
  obtain ⟨b,y⟩ := cleaned_spec d w u Subset.rfl
  refine ⟨_,_,.run r,b,y,?_⟩
  have a := charge_le (d:=d) (D:=D) (s:=s) u.march
  have y : s.card ≤ s.card^2 := by nlinarith
  unfold budget
  ring_nf at l a ⊢
  omega

end Seed

end
end FastLDMI.Arms.TJ
