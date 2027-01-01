import FastLDMI.HI.Code.Initial

/-! # Compiling the two bounded searches -/
set_option maxHeartbeats 900000
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

local notation "S" => Session T I R K
local notation "N" => size T I R
local notation "J" => Mat (Axes T I) K
local notation "D" => Move T I R K

def runTime (p : J × ℕ) := 3000*N^2 + loopTime z K (2*z.real.len + p.2,p.2,z.begin p.1)

def execute : Plan z K (fun p : J × ℕ => z.run p.1 p.2) (runTime z K) := by
  let d := Cell.right z K J ℕ
  let n : Cell z K (fun _ : J × ℕ => z.real.len) 1 := .op (.len .real)
  let fuel := (n.use .double).binary d .plus
  let seed := (start z K).first ℕ
  let args := fuel.plan.pair (d.plan.pair seed)
  apply (args.seq (loop z K)).cap
  intro x
  have pos : 0 < N^2 := pow_pos size.pos _
  simp only [Atom.ticks,runTime]
  omega

def solveTime (a : J) := runTime z K (a,z.real.len+1) + 100

def solve : Plan z K (fun a : J => z.solve a) (solveTime z K) := by
  let n : Cell z K (fun _ : J => z.real.len) 1 := .op (.len .real)
  let t := n.binary (.op .oneNat) .plus
  let args := (Cell.input z K J).pair t
  let run := args.plan.seq (execute z K)
  let m := Cell.input z K D
  let win := (Cell.right z K D (Victory T I)).use .present
  let answer := m.cases (.op .absent) win
  apply (run.seq answer.plan).fit
  · intro x
    simp only [Schedule.solve,id_eq]
    cases z.run x (z.real.len+1) <;> rfl
  intro x
  simp only [solveTime,Atom.ticks,id_eq]
  omega

def captureTime (a : J) := solveTime z K a + 100 +
  match z.solve a with
  | none => 0
  | some w => runTime z K (a,w.distance)

def capture : Plan z K (fun a : J => z.capture a) (captureTime z K) := by
  let a := Cell.left z K J (Victory T I)
  let w := Cell.right z K J (Victory T I)
  let args := a.pair (w.use .distance)
  let run := args.plan.seq (execute z K)
  let m := Cell.right z K (J × Victory T I) D
  let s := Cell.right z K ((J × Victory T I) × D) S
  let win := (((w.first D).first S).pair s).use .present
  let answer := m.cases win (.op .absent)
  let miss := Cell.op (A := J) (z := z) (K := K) (.absent (B := Victory T I × S))
  apply ((solve z K).option miss.plan (run.letIn answer.plan)).fit
  · intro x
    simp only [Schedule.capture,id_eq]
    cases z.solve x with
    | none => rfl
    | some v =>
      simp only
      cases z.run x v.distance <;> rfl
  intro x
  simp only [captureTime,Atom.ticks]
  cases z.solve x <;> simp only [←Nat.add_assoc] <;> ring_nf <;> omega

variable {z K} {M : Mat (Axes T I) K} {d : ℕ}

theorem run_bound (room : 2 * Fintype.card I < Fintype.card R)
    (alt : Alt M) (h : d ≤ N) :
    runTime z K (M,d) ≤ 17000000*N^2 := by
  have cost := loop_bound (z.ready alt d) h room
  have i : z.real.len < N := by rw [Axis.length_eq]; exact size.real
  have k : (2*z.real.len+d)*N ≤ 3*N^2 := by
    rw [pow_two,←mul_assoc]
    exact Nat.mul_le_mul_right N (by omega)
  have pos : 0 < N^2 := pow_pos size.pos _
  simp only [runTime]
  omega

theorem capture_bound (room : 2 * Fintype.card I < Fintype.card R)
    (alt : Alt M) :
    captureTime z K M ≤ 35000000*N^2 := by
  have first : z.real.len+1 ≤ N := by rw [Axis.length_eq]; exact size.real
  have pos : 0 < N^2 := pow_pos size.pos _
  have a := run_bound (z := z) room alt first
  simp only [captureTime,solveTime]
  cases e : z.solve M with
  | none => dsimp only; omega
  | some w =>
    have c := z.correct room alt
    rw [e] at c
    have ok : w.Valid M := c
    have b := run_bound (z := z) room alt (ok.bound.trans size.real.le)
    dsimp only
    omega

end FastLDMI.HI.Code
