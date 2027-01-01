import FastLDMI.TS2.Current.Cost
import FastLDMI.Canopy.Gauge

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

open Recursive
variable {m : ℕ} {Q G B : PairTable m K} {p : Labels m} {α : Labels m → K}
    {u : Axis (Space m)} {S : Chart (Nodes m) (Fin m) K}
    {W : Finset (Space m)} {t : Fin k → Event (Space m) K}

variable [DecidableEq K]

def value (u : Axis (Space m)) (Q : PairTable m K) (α : Labels m → K)
    (b : Stripe (Space m) K) (t : Fin k → Event (Space m) K) := do
  let q ← ref b.q
  let l ← score u q
  let G ← Harvest.Code.gauge (ord m) b
  let a ← seed u G Q α
  let z ← sweep u t a
  Pulse.join z l

def Result (S : Chart (Nodes m) (Fin m) K) (Q : PairTable m K) (α : Labels m → K)
    (L : Matrix (Space m) (Space m) K) (r : (Space m → K) × ℤ) :=
  r.1 = Gauge.pull L (source (Q *ᵥ α)) ∧
    ∀ J, (plant S).paired id J → cost (plant S).pay J ≤ r.2

theorem value_val (u : Axis (Space m)) (w : Unroll.Path (plant S) W t)
    (a : Alt S.mat) (q : Localized Q) (α : Labels m → K) :
    Result S Q α (w.L k) (value u Q α (w.x 0) t).val := by
  simp only [Result,value,bind_val,ref_val,score_val,Harvest.Code.gauge_val,
    Pulse.join,initial u w a q,sweep_val w]
  exact ⟨trivial,fun _ h => permitted w h⟩

theorem square_bound {n : ℕ} (h : m ≤ n)
    {x y z w : ℕ} (a : x ≤ 3 + n*20) (b : y ≤ 500*(m+1)^2)
    (c : z ≤ 300*(n+1)^2) (d : w ≤ 32*(n+1)^2) :
    1+1+(x+1+(y+1+(z+1+(w+1+4)))) ≤ 900*(n+1)^2 := by
  nlinarith only [h,a,b,c,d,Nat.zero_le n,Nat.zero_le m,Nat.zero_le (n^2)]

theorem value_time (u : Axis (Space m)) (t : Fin k → Event (Space m) K)
    (Q : PairTable m K) (α : Labels m → K) (b : Stripe (Space m) K)
    (e : m ≤ u.len) (r : k ≤ u.len) :
    (value u Q α b t).time ≤ 900*(u.len+1)^2 := by
  have a := Harvest.Code.gauge_le (ord m) b
  rw [show (ord m).len = m by simp [ord,Axis.len,Axis.indices]] at a
  simp only [value,bind_time,bind_val,ref_val,ref_time,Pulse.join]
  exact square_bound e (score_time u b.q) a (seed_time u _ _ _ e) (sweep_time u t _ r)

end Current

end
end FastLDMI.TS2
