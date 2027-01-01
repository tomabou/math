import FastLDMI.Audit.Signed.Score
import FastLDMI.TS2.Launch.Run

/-!
# Magnitudes of the signed registers at launch

`spool` uses the stored prices at unrolling, while `on` uses the
current prices. These two streams need not coincide. Both are charged
folds and both are bounded by the same input storage envelope.
-/
open LDMI Matrix Finset
namespace FastLDMI.Audit.Signed
open Polar Bundle Arbor Global TS2 TS2.Recursive
open Pulse (bind_val ref_val)
noncomputable section

variable {m : ℕ} {K : Type} [Field K] [DecidableEq K]
    {x : Store (Space m) K} {b : ℤ} {L : Matrix (Space m) (Space m) K}
    {S : Chart (Nodes m) (Fin m) K}


theorem spool_score (d : Axis (Space m)) (Q : PairTable m K) (α : Labels m → K)
    (x : Store (Space m) K) :
    (Current.spool d Q α x).val.2 =
      (Current.score d (Unroll.unroll d x).val.1.q).val := by
  rfl

theorem spool_box (d : Axis (Space m)) (Q : PairTable m K) (α : Labels m → K)
    (a : Alt S.mat) (f : Arbor.Forest (plant S) All x L) (u : Filed x b) :
    0 ≤ (Current.spool d Q α x).val.2 ∧ (Current.spool d Q α x).val.2 ≤ d.len*b := by
  rw [spool_score,Current.score_val]
  exact norm_box d (u.archive d a f)

/-- The four successive additions in `Launch.on`. -/
structure Registers (M score c l duration : ℤ) : Prop where
  localSum : 0 ≤ score ∧ score ≤ M
  archive : 0 ≤ c ∧ c ≤ M
  start : l = (Pulse.intAdd score score).val
  span : duration =
    (Pulse.intAdd (Pulse.intAdd (Pulse.intAdd l l).val c).val 1).val
  start_range : 0 ≤ l ∧ l ≤ 2*M
  twice : 0 ≤ l+l ∧ l+l ≤ 4*M
  prior : 0 ≤ l+l+c ∧ l+l+c ≤ 5*M
  bound : 1 ≤ duration ∧ duration ≤ 5*M+1

theorem Registers.of_sums {M b c : ℤ} (p : 0 ≤ b ∧ b ≤ M) (q : 0 ≤ c ∧ c ≤ M) :
    Registers M b c (b+b) (Launch.gap (b+b) c) := by
  unfold Launch.gap
  exact ⟨p,q,rfl,rfl,by omega,by omega,by omega,by omega⟩

theorem limits (d : Axis (Space m)) (Q : PairTable m K) (α : Labels m → K)
    (a : Alt S.mat) (f : Arbor.Forest (plant S) All x L) (u : Filed x b) :
    let r := (Current.spool d Q α x).val
    let l := Launch.start x.q
    Registers (d.len*b) (Current.score d x.q).val r.2 l (Launch.gap l r.2) := by
  have g := norm_box d u.current
  have z := spool_box d Q α a f u
  simp only [Launch.start,Current.score_val]
  exact Registers.of_sums g z

end
end FastLDMI.Audit.Signed
