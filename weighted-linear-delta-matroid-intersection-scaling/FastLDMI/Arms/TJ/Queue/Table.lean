import FastLDMI.Arms.TJ.Queue.Matrix

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Queue

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

variable {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : I → I → K} {S : Finset (Lane.Idx A I)} {a₀ b₀ : A}
    {p₀ : Lane.Idx A I × Lane.Idx A I}
open Lane Crowd Group

variable {W : List (Label (Idx A I) K)} {Y : Label (Idx A I) K}
    {U : Finset (Idx A I)} {φ : Idx A I → Idx A I} {n : ℕ}
    {ρ : I → K} {o : Order (Idx A I)} {omitAt : ℕ → Bool}

variable {F : TF.Book V K W.length} {e : Fin W.length} {pick : Fin W.length → V}

structure Table (h : V → V) (B : Matrix V V K) (s : Finset V)
    (l : List V) (C : V → V → K) (v : I → V → K)
    (z : I → Finset V) (L : List (Band I V K))
    (J : V → Board I K) (T : List (I × I)) (π : A → V) (H : I → I → K)
    (W : List (Label (Idx A I) K)) (F : TF.Book V K W.length) : Prop where
  plan : Program h B s l C v z L J T π H
  report : Report π J H T W
  sheet : TF.Sheet (feed π J H) (above A v) (extra A z) W F

theorem Program.upper_zero (p : Program h B s l C v z L J T π H) :
    Dag.Ordered (view (symbols (feed π J H)) 0) := by
  have k := p.upper 0
  rwa [wide_zero] at k

theorem Program.table (p : Program h B s l C v z L J T π H)
    (q : Report π J H T W) : ∃ F, Table h B s l C v z L J T π H W F := by
  obtain ⟨F,u⟩ := sheet_exists p.upper_zero (above A v) (extra A z) W
  exact ⟨_,p,q,u⟩

namespace Table

theorem dot (p : Table h B s l C v z L J T π H W F) (r : V → K) (i : Fin W.length) :
    r ⬝ᵥ F.arm i = (W.get i).2.f.val (wide A (TF.row v r)) := by
  rw [p.sheet.dot,above_row]

theorem lead (p : Table h B s l C v z L J T π H W F) (a : F.starts r e) :
    Leading (wide A (TF.row v r)) (W.get e) W := by
  rw [← above_row]
  exact p.sheet.lead a

theorem miss (p : Table h B s l C v z L J T π H W F) (d : Axis V)
    (r : V → K) (m : F.silent r) : blank s r := by
  apply p.plan.quiet d
  apply p.report.silent
  intro x k
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp k
  rw [← p.dot]
  exact m i

theorem inside (p : Table h B s l C v z L J T π H W F)
    (i : Fin W.length) : Supp s (F.arm i) := by
  intro j u
  have h : TF.row (above A v) (Star.unitVec K j) = 0 := by
    funext t
    rw [TF.row,Star.unit_dot]
    exact p.plan.support _ _ u
  rw [← Star.unit_dot j (F.arm i),p.sheet.dot,h,Term.zero]

end Table

end Queue

end
end FastLDMI.Arms.TJ
