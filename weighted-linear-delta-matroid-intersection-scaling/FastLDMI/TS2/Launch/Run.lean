import FastLDMI.TS2.Launch.Move
import FastLDMI.Tier.Install.Visible

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Launch

open Recursive Activation Gauge Current
variable {m : ℕ} {K : Type} [Field K]
    {L M R : Matrix (Space m) (Space m) K} {B G Q : PairTable m K}
    {S : Chart (Nodes m) (Fin m) K} {α g : Labels m → K} {d : Axis (Space m)}
    {x y z : Store (Space m) K} {l u : ℤ}

open Pulse (ref read test tab fill test_val test_time tab_val tab_le fill_val fill_time
  cell equal fadd fsub fmul intAdd bind_time bind_val ref_val ref_time)

variable [DecidableEq K] {β : MM.Bank} {γ ε : ℝ} {N : ℕ}
    {r : (Space m → K) × ℤ}

def on (d : Axis (Space m)) (β : MM.Bank) (x : Store (Space m) K)
    (r : (Space m → K) × ℤ) := do
  let p ← Tier.Install.partners d
  let h ← ref (main m)
  let z ← Pulse.fst r
  let c ← Pulse.snd r
  let q ← ref x.q
  let b ← score d q
  let l ← intAdd b b
  let a ← intAdd l l
  let k ← intAdd a c
  let u ← intAdd k 1
  let y ← write d p x h l z
  moving d β p h u y

def run (d : Axis (Space m)) (β : MM.Bank) (x : Store (Space m) K) (Q : PairTable m K)
    (α : Labels m → K) := do
  let t ← spool d Q α x
  on d β x t

def price (γ ε : ℝ) (N n : ℕ) := 1400*(n+1)^2 + movingCost γ ε N n

private theorem enough {n c : ℕ} :
    1100*(n+1)^2+1+
      (4+n*16+1+(2+(2+1+(2+1+(2+(3+n*20+1+
        (3+1+(3+1+(3+1+(3+1+(150*(n+1)^2+1+c))))))))))) ≤ 1400*(n+1)^2+c := by
  nlinarith [Nat.zero_le n,Nat.zero_le (n^2)]

theorem run_ok (v : Safe (Tier.plain (first S (Q *ᵥ α))) (main m))
    (a : Alt S.mat) (F : Arbor.Forest (plant S) All x L) (q : Localized Q)
    (s : Gliding.Flight.Fleet β ε γ) (t : d.len ≤ N) :
    (run d β x Q α).Ensures (Cert S (Q *ᵥ α)) (price γ ε N d.len) := by
  have e := spool_ok d a F q α
  have h := move_ok v a F e.1 s t
  unfold run on price
  apply Pulse.after_le e.2 enough
  apply Pulse.fixed (Tier.Install.partners_val d) (Tier.Install.partners_time d)
  apply Pulse.local_read
  apply Pulse.after_time (n:=2) le_rfl
  apply Pulse.after_time (n:=2) le_rfl
  apply Pulse.local_read
  apply Pulse.fixed (score_val d x.q) (score_time d x.q)
  apply Pulse.after_time (n:=3) le_rfl
  apply Pulse.after_time (n:=3) le_rfl
  apply Pulse.after_time (n:=3) le_rfl
  apply Pulse.after_time (n:=3) le_rfl
  apply Pulse.fixed (write_val d x _ _) (write_time d _ _ _ _ _)
  exact h

end Launch

end
end FastLDMI.TS2
