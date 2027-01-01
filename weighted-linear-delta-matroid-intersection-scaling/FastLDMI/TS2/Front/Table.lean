import FastLDMI.TS2.Front.Coefficient
import FastLDMI.TimeSplit.Rectangle

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Buckets
noncomputable section
namespace Front

open MM Schur
open Pulse (ref read put tab cons roll plus test test_val test_time bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n l j k m : ℕ} {L M : List V} {w : V → ℕ} {x y : V}
    {A : Matrix V (Fin n) K} {s : Seed}

variable {P Q : Picks V K n} {r : Report K m n} {e : Fin m → V}

open Pulse (fill fill_time fill_val vector vector_val vector_time invoke invoke_val invoke_time)
variable {d : Bank} {D : Finset V}

def transposed (H : Fin m → Node V K n) :=
  fill (Strip.fin n) (Strip.fin m) fun j i => do
    let k ← read H i
    let r ← Pulse.snd k
    read r j

theorem transposed_time (H : Fin m → Node V K n) :
    (transposed H).time ≤ 6+n*(8+m*14) := by
  refine (fill_time _ _ (n:=10) (fun _ _ => le_rfl)).trans ?_
  simp only [Strip.fin_len]
  exact le_rfl

def table (d : Bank) (P : Picks V K n) (A : Matrix V (Fin n) K) (e : Fin m → V) := do
  let H ← vector P
  let G ← transposed H
  let Y ← sample A e
  invoke (TimeSplit.run d Y G)

theorem table_val (g : d.Good) (t : Choice w A D P) (e : Fin m → V) (i : Fin m)
    (j : Fin P.length) :
    (table d P A e).val i j = coeff P A (e i) (code P j) := by
  simp only [table,bind_val,vector_val,invoke_val,TimeSplit.run_eq g,t.eval]
  rfl

def expense (d : Bank) (K : Type) [Field K] (m n l : ℕ) :=
  20+l*7+n*(8+l*14)+m*(8+n*15)+TimeSplit.time d K m n l

theorem table_time (g : d.Good) (P : Picks V K n) (A : Matrix V (Fin n) K) (e : Fin m → V) :
    (table d P A e).time ≤ expense d K m n P.length := by
  have h := transposed_time P.get
  have i := sample_time A e
  simp only [expense,table,bind_time,vector_time,vector_val,invoke_time,TimeSplit.run_eq g]
  omega

end Front

end
end FastLDMI.TS2
