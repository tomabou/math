import FastLDMI.Prefer.Local

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Prefer
open Polar Arbor Unroll Replay MM MM.Schur TimeSplit Response
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n k : ℕ} {P Q : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {e : V ≃ Fin n} {R : Matrix (Fin k) V K} {w : Path P D s}
  {o : Adapt.Output K k n} {t : ℕ}
open Crossing
variable {i j : V} {a b : Fin k} {A B : Matrix V V K} {f : V → K} {C : Finset V}
namespace Plan
variable (g : Plan Q w e R o) (u : Ridge.Short s)
include g

include u
theorem agreement (d : ¬Mark s D a) (b : t ≤ a.val) (i : V) (r : i ∈ (s a).scope) :
    (basis w e o t) i = w.L t i ∧ prices w e o t i = (w.x t).q i := by
  induction t generalizing i with
  | zero =>
    have p : i ∉ D := fun h => d ⟨i,mem_inter.mpr ⟨h,r⟩⟩
    constructor
    · change Ground.turn D (w.L 0) i = _
      ext j; simp [Ground.turn,p]
    · simp [prices,Adapt.prices,Adapt.trace,Response.initial,flipPrice,p]
  | succ t ih =>
    let x : Fin k := ⟨t,lt_of_lt_of_le (show t < a.val from b) a.isLt.le⟩
    have v := ih (by omega)
    rw [Response.step w e o x,(w.step x).matrix,g.price x,(w.step x).price,pay]
    by_cases z : i ∈ (s x).scope
    · have e₀ := w.laminar (a:=x) (b:=a) (by exact Nat.le_of_succ_le b) z r
      have n : ¬ Mark s D x := fun ⟨i,h⟩ => d ⟨i,inter_subset_inter_left e₀ h⟩
      obtain ⟨f,m⟩ := g.choice u n (fun j y => v _ (e₀ y))
      rw [f,m,if_pos z,if_pos z,grow,(v i r).2]
      refine ⟨?_,rfl⟩
      by_cases y : i = (s x).hub
      · subst i
        rw [fan_row,fan_row]
        exact masked_mul (fun _ p => (w.step x).mask p) (fun j k => (v j (e₀ k)).1)
      rw [other_row y,other_row y]; exact (v i r).1
    have p : i ≠ (acts e o x).hub := fun y => z (y.symm ▸ (g.correct x).hub)
    have q : i ≠ (s x).hub := fun y => z (y.symm ▸ (w.step x).hub)
    rw [other_row p,other_row q,if_neg z,if_neg z]
    exact v i r

theorem kept (a : Fin k) (d : ¬Mark s D a) :
    Veil.act (Fold.labels s (acts e o) (prices w e o) a) = Veil.act (s a) := by
  obtain ⟨h,v⟩ := g.choice u d (g.agreement u d le_rfl)
  change fan (acts e o a).hub (acts e o a).row = _
  rw [h,v];rfl

end Plan

end
end FastLDMI.Prefer
