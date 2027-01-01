import FastLDMI.TS2.Current.Block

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

theorem view_time {W T U : Type} {n : ℕ} (x : W ⊕ T)
    {f : W → Pulse U} {g : T → Pulse U} (w : ∀ i, (f i).time ≤ n)
    (p : ∀ j, (g j).time ≤ n) : (Pulse.view x f g).time ≤ 3+n := by
  cases x with
  | inl i => exact Nat.add_le_add_left (w i) 3
  | inr j => exact Nat.add_le_add_left (p j) 3

theorem generate_time (u : Axis (Space m)) (G B : PairTable m K) :
    (tab u fun x => Pulse.view x (fun _ => ref 0) (fun p => entry G B p p)).time ≤
    4 + u.len*107 := by
  apply tab_le (n:=103) u
  exact fun i => view_time (n:=100) i (fun _ => by rw [ref_time];decide)
    (fun j => entry_time G B j j)

theorem seed_time (u : Axis (Space m)) (G Q : PairTable m K) (α : Labels m → K)
    (e : m ≤ u.len) : (seed u G Q α).time ≤ 300*(u.len+1)^2 := by
  have p := tab_le (pairs m) (emit_time Q α)
  rw [pairs_len] at p
  rw [seed,bind_time,bind_time]
  refine (Nat.add_le_add (Nat.add_le_add_right p _)
    (Nat.add_le_add (Nat.add_le_add_right (replicate_time _) _) (generate_time _ _ _))).trans ?_
  nlinarith [Nat.zero_le u.len,Nat.zero_le m,Nat.zero_le (u.len^2)]

theorem initial (u : Axis (Space m)) (w : Unroll.Path (plant S) W t) (a : Alt S.mat)
    (q : Localized Q) (α : Labels m → K) :
    (seed u ((w.L 0).submatrix inr inr) Q α).val =
      Gauge.pull (w.L 0) (source (Q *ᵥ α)) :=
  (seed_val u (intact w a) q α).trans (readout w a _)

end Current

end
end FastLDMI.TS2
