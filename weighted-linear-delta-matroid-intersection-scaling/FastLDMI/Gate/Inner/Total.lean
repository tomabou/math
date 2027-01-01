import FastLDMI.TS2.Flat.Survey

/-! # Totality of the flat evaluator and of the coordinate survey on arbitrary data -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Gate.Inner
open Polar Arms TS2
noncomputable section
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3200
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {h : V → V} {B : Matrix V V K} {d : Axis V} {X : Site V K}
  {f : V → K} {k m n N : ℕ}

def Returns {A D : Type} (r : Scaling.Task A D) (x : A) : Prop :=
  ∃ y t, r x y t

theorem eval (E : TF.Engine V K) (r : V → K) :
    Returns (Flat.evaluator E) r :=
  ⟨(E.eval r).result,(E.eval r).time,rfl,rfl⟩

theorem scan (a : Axis V) (D : Scan.Data V K) [DecidableEq K] :
    ∃ s y t, Scan.Compute a D s y t :=
  ⟨Scan.output a D,(Scan.output a D).label D,
    (Scan.Machine.Code.partition a K).time D,rfl,rfl⟩

open Coordinates
variable [DecidableEq K]

/-- Correctness of the coordinates requires additional geometric conditions.
Their computation uses a bounded scan followed by a queue shrinking its live set. -/
theorem pour (d : Axis V) (h : V → V) (B : Matrix V V K) (f : V → K) (s : Finset V) :
    ∃ P u t, Pour d h B s f P u t := by
  obtain ⟨_,_,_,a⟩ := scan (localAxis _) (part d h B s f)
  have q : ∃ R j, Inspect d h B s f R j := ⟨_,_,.go a⟩
  obtain ⟨R,j,z⟩ := q
  obtain ⟨_,_,g⟩ :=
    queued R.labels (arcs B R).result R.live (incomingCount B R).result
  exact ⟨_,_,_,.order z g⟩

theorem survey (d : Axis V) (h : V → V) (B : Matrix V V K) (f : V → K) :
    Returns (Flat.survey d h B) f := by
  obtain ⟨P,u,t,a⟩ := pour d h B f univ
  exact ⟨P,t,u,a⟩

end
end FastLDMI.Gate.Inner
