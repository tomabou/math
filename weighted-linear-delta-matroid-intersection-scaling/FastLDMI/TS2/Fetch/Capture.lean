import FastLDMI.TS2.Fetch.Cost

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Fetch

open Dag
variable {n : ℕ} {K : Type} [Field K] [DecidableEq K] {k c : ℕ}
    {M : Fin n → Symbol (Fin n) K} {s t a w : Finset (Fin n)}
    {x : Symbol (Fin n) K} {u : List (Mark (Fin n) K)}
    {T : List (Fin n × Fin n)} {S : List (Script (Fin n) K)}
    {C : Dag.Board (Fin n) K}
variable {P : Script (Fin n) K} {i : Fin n} {v : Fin n × Fin n}
    {l : List (Dag.Label (Fin n) K)} {d : List (Key n)}

open TF
variable {V : Type} {U : List (Entry V K)} {E : Engine V K} {q : List V}
    {D F : List (List V)} {m b : ℕ}

variable [Fintype V] [DecidableEq V] {h : V → V} {B : Matrix V V K}
    {A : Site V K} {Y : List (Band (Fin n) V K)}
    {r : Fin n → V → K} {z : Fin n → Finset V}
    {G : Book V K l.length} {o : Order (Fin n)} {o' : AxesOrder}

inductive Capture (ol : AxesOrder) (B : Matrix V V K) (A : Site V K) (U : List (Entry V K)) :
    Engine V K → ℕ → Prop
  | compile {E b} :
      Weave (ol (width U)) (setup (width U) B A U).result.1 (setup (width U) B A U).result.2 U E b →
      Capture ol B A U E (startCost U+(setup (width U) B A U).time+b)

theorem capture_exists (axis : Axis V) {Q : List (Site V K)} (ol : AxesOrder)
    (u : Loaded h B c U Q) (p : Slice h B A.zone Q)
    (a : A.Active h B) (k : 2 < A.zone.card) :
    ∃ E m, Capture ol B A U E m := by
  obtain ⟨P,v,d,rfl,y⟩ := Pack.exists_pack u (n := width U) (l := 0) (Nat.zero_add _)
  obtain ⟨J,b,z⟩ := weave_total axis (ol _) y (y.setup_plan k a p)
  exact ⟨_,_,.compile z⟩

theorem Capture.sound {Q : List (Site V K)} {ol : AxesOrder}
    (axis : Axis V) (u : Loaded h B c U Q) (p : Slice h B A.zone Q)
    (a : A.Active h B) (k : 2 < A.zone.card) (s : Solid U) (w : Capture ol B A U E m) :
    m ≤ (4*c+60000000)*A.zone.card^2 ∧
      (∃ n, ∃ F : Book V K n, F.Rule h B A ∧ TF.Good E F (c+150000000)) ∧ Fast E ∧ Unique E := by
  have r := u.width_eq p.march
  obtain ⟨P,v,d,rfl,y⟩ := Pack.exists_pack u (n := width U) (l := 0) (Nat.zero_add _)
  cases w with
  | @compile b z =>
    obtain ⟨t,F⟩ := z.sound axis y (y.setup_plan k a p) s
    refine ⟨?_,F⟩
    have h := startCost_bound U
    have q := y.setup_time A
    rw [r] at h
    have q' := q.trans (show (c+150)*(width U+1)^2 ≤ (c+150)*(A.zone.card+1)^2 by rw [r])
    have g : (A.zone.card+1)^2 ≤ 4*A.zone.card^2 := by nlinarith
    have t₁ := q'.trans (Nat.mul_le_mul_left _ g)
    have t₂ := t.trans (Nat.mul_le_mul_left _ g)
    have h' := h.trans (show 40*(A.zone.card+1) ≤ 80*A.zone.card^2 by nlinarith)
    ring_nf at *
    omega

end Fetch

end
end FastLDMI.TS2
