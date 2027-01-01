import FastLDMI.TS2.Current.Tape
import FastLDMI.Pulse.Scalar

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Current

open Pulse (ref read fmul fsub tab tab_val tab_le bind_val bind_time ref_val ref_time
  test test_val test_time equal)
open Unroll
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {v : Axis V} {P : Input V K} {r f : V → K} {k : ℕ}
    {x y : Stripe V K} {D : Finset V} {s : Fin k → Event V K}
    {o : Event V K} {L M : Matrix V V K} {h : V}

def score (v : Axis V) (q : V → ℤ) := Pulse.roll v.indices (fun i => do
  let a ← read q i
  let z ← Pulse.scalar .absolute a
  Pulse.scalar .ofNat z) 0 Pulse.intAdd

theorem score_val (v : Axis V) (q : V → ℤ) : (score v q).val = Activation.norm q := by
  have e : v.indices.toFinset = univ := by ext;simp [v.contains]
  rw [score,Pulse.roll_val,Activation.norm,←e,List.sum_toFinset _ v.nodup]
  simp only [bind_val,Pulse.read,Pulse.scalar,ref_val,Pulse.Unary.apply,
    Int.natCast_natAbs,Pulse.intAdd]
  generalize v.indices = l
  induction l with
  | nil => rfl
  | cons i t ih => simp [ih]

theorem score_time (v : Axis V) (q : V → ℤ) : (score v q).time ≤ 3+v.len*20 := by
  exact Pulse.roll_le (n:=11) (m:=3) v.indices 0 Pulse.intAdd
    (fun _ => le_rfl) (fun _ _ => le_rfl)

theorem upper (q : V → ℤ) (J : Finset V) : cost q J ≤ Activation.norm q := by
  apply (le_abs_self _).trans
  exact (abs_sum_le_sum_abs q J).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ J) (fun _ _ _ => abs_nonneg _))

variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {S : Chart T I K} {W : Finset (Axes T I)} {t : Fin k → Event (Axes T I) K}

theorem cap (p : Unroll.Path (plant S) W t) (d : Finset I) :
    cost (plant S).pay (axes ∅ d) ≤ Activation.norm (p.x 0).q := by
  have e : cost (plant S).pay (axes ∅ d) = cost (p.x 0).q (axes ∅ d) := by
    have w (j : I) :=
      same (p.valid 0) p.bottom (inr (inl j)) (by simp [plant,mate])
    simp only [cost,axes,sum_disjSum,sum_empty,zero_add]
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun j _ => (w j).symm
  rw [e]
  exact upper _ _

theorem permitted (p : Unroll.Path (plant S) W t) {J : Finset (Axes T I)}
    (r : (plant S).paired id J) :
    cost (plant S).pay J ≤ Activation.norm (p.x 0).q := by
  obtain ⟨d,rfl⟩ := (Arbor.paired _ _).mp r
  exact cap p d

end Current

end
end FastLDMI.TS2
