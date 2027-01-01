import FastLDMI.TS2.Strip.Vector

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}
variable {U : I → Finset V} {A : Bank I V K} {F : Lookup I V K}
    {L M : Work I V K} {X : Item I V K}

open Dag Coordinates
variable [Fintype I] [DecidableEq I] [DecidableEq K]
variable {p : Rig I V} {P : List (Site V K)} {R : Bank I V K} {l m o : ℕ}

def emit (p : Rig I V) (A : Bank I V K) (f : V → K) (q : I) := do
  let x ← read A q
  vector p.u f x

theorem emit_time (v : ∀ q, Valid B (U q) (A q)) (p : Rig I V) (f : V → K) (q : I) :
    (emit p A f q).time ≤ 54 + 200*p.n := by
  have t := vector_time p.u f (A q) ((v q).size.trans (by rw [Axis.length_eq];exact card_le_univ _))
  rw [axis p.u p.α] at t
  rw [emit,bind_time]
  simp only [Pulse.read]
  omega

/-- All response vectors to one probe, including zero vectors on
selected supports where the two-probe test fails for every partner. -/
def sweep (p : Rig I V) (h : V → V) (B : Matrix V V K) (U : I → Finset V) (f : V → K) := do
  let A ← solve p h B U
  tab p.d (emit p A f)

def total (p : Rig I V) (K : Type) [Field K] :=
  6 + charge p K + p.k*(58+200*p.n)

theorem sweep_ok (g : p.Good) (w : ∀ q, Whole h (U q)) (c : Clean h B univ) (f : V → K) :
    let X := sweep p h B U f
    (∀ q, Signal B (U q) f (X.val q) ∧ Supp (U q) (X.val q)) ∧ X.time ≤ total p K := by
  obtain ⟨r,u⟩ := solve_ok g w c
  constructor
  · exact fun q => vector_spec p.u f (r q)
  have j := tab_le p.d (emit_time r p f)
  rw [axis p.d p.δ,show 54+200*p.n+4 = 58+200*p.n by omega] at j
  simp only [sweep,bind_time,total]
  omega

end Strip

end
end FastLDMI.TS2
