import FastLDMI.TS2.Strip.Check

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


def loop (B : Matrix V V K) (F : Lookup I V K) (A : Bank I V K) (L : Work I V K) (q : I) := do
  let x ← read A q
  let p ← Cache.base V K
  let b ← roll L ref p (carry B F q x)
  b.put x

def batch (d : Axis I) (B : Matrix V V K) (F : Lookup I V K)
    (A : Bank I V K) (L : Work I V K) := tab d (loop B F A L)

theorem loop_time (z : Chain h B U s L t) (r : Table B A F) (a : Solved B U t A) (q : I) :
    (loop B F A L q).time ≤ 40+56*t.card+L.length*(255+120*(s.card-t.card)) := by
  have c := time_fold z r q
  have f := Cache.put_time (fold B F q (A q) L).val (A q)
  have l := a.len q
  change 4 + (12 + ((fold B F q (A q) L).time+1+
    ((fold B F q (A q) L).val.put (A q)).time)) ≤ _
  omega

theorem batch_time (d : Axis I) (z : Chain h B U s L t) (r : Table B A F) (a : Solved B U t A) :
    (batch d B F A L).time ≤ (d.len+1) *
      (60*(t.card+1)+L.length*(255+120*(s.card-t.card))) := by
  apply (tab_le d (loop_time z r a)).trans
  rw [Nat.succ_mul d.len]
  exact Nat.add_le_add (show 4 ≤ 60*(t.card+1)+L.length*(255+120*(s.card-t.card)) by omega)
    (Nat.mul_le_mul_left d.len (show 40+56*t.card+L.length*(255+120*(s.card-t.card))+4 ≤
      60*(t.card+1)+L.length*(255+120*(s.card-t.card)) by omega)) |>.trans (Nat.add_comm ..).le

theorem batch_val (d : Axis I) (z : Chain h B U s L t) (c : Clean h B s)
    (w : ∀ q, Whole h (U q)) (r : Table B A F) (a : Solved B U t A) :
    Solved B U s (batch d B F A L).val :=
  fun q => solve_fold z c r a q (w q)

end Strip

end
end FastLDMI.TS2
