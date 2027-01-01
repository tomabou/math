import FastLDMI.HI.Code.Reaction

/-! # The charged main loop

The current state and the stopping round travel together. Its general
time function is the cost of this iteration program, even on malformed
states. A valid trace satisfies the amortized estimate below.
-/
set_option maxHeartbeats 900000
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

local notation "S" => Session T I R K
local notation "N" => size T I R
local notation "D" => Move T I R K
local notation "J" => ℕ × S

def guarded (p : J) : (J) ⊕ D :=
  if p.2.round = p.1 then inr (inl p.2)
  else match z.step p.2 with
  | inl u => inl (p.1,u)
  | inr w => inr (inr w)

def guardTime (p : J) := 100 + if p.2.round = p.1 then 0 else stepTime z K p.2

def guardStep : Plan z K (guarded z K) (guardTime z K) := by
  let p := Cell.input z K (J)
  let test := (p.snd.use .round).binary p.fst .same
  let stop := (p.snd.use (.inL (B := Victory T I))).use (.inR (A := J))
  let m := Cell.right z K (J) D
  let u := Cell.right z K ((J) × D) S
  let w := Cell.right z K ((J) × D) (Victory T I)
  let next := (((p.fst.first D).first S).pair u).use (.inL (B := D))
  let won := (w.use (.inR (A := S))).use (.inR (A := J))
  let choose := m.cases next won
  let go := (p.snd.plan.seq (step z K)).letIn choose.plan
  apply (test.plan.branch stop.plan go).fit
  · intro x; simp only [guarded,id_eq]; cases z.step x.2 <;> rfl
  intro x
  simp only [id_eq,Atom.ticks,guardTime]
  split <;> omega

def recover : (J) ⊕ D → D
  | inl p => inl p.2
  | inr v => v

def recoverCell : Cell z K (@recover T I R K) 20 := by
  let p := Cell.input z K ((J) ⊕ D)
  let left := Cell.right z K ((J) ⊕ D) (J)
  let right := Cell.right z K ((J) ⊕ D) D
  let out := p.cases (left.snd.use (.inL (B := Victory T I))) right
  exact (out.cap (m := 20) (of_decide_eq_true rfl)).cast (by intro x; cases x <;> rfl)

theorem recover_loop (target fuel : ℕ) (s : S) :
    recover K (repeatStep (guarded z K) fuel (target,s)) = z.loop target fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [Schedule.loop,repeatStep,guarded]
    by_cases eq : s.round = target
    · simp only [if_pos eq]; rfl
    simp only [if_neg eq]
    cases z.step s with
    | inl u => exact ih u
    | inr w => rfl

def loopTime (p : ℕ × J) :=
  repeatTime (guarded z K) (guardStep z K).time p.1 p.2

def loop : Plan z K (fun p : ℕ × J => z.loop p.2.1 p.1 p.2.2)
    (fun p => 40 + loopTime z K p) := by
  let f := (Cell.left z K ℕ (J)).plan
  let a := (Cell.right z K ℕ (J)).plan
  let it : Plan z K (fun p : ℕ × J => repeatStep (guarded z K) p.1 p.2)
      (fun p => 4 + loopTime z K p) :=
    ⟨_,.repeat f.run a.run (guardStep z K).run,fun p =>
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (f.le p) (a.le p)) 2) _⟩
  apply (it.seq (recoverCell z K).plan).fit
  · intro p; exact recover_loop z K _ _ _
  intro p; omega

variable {z K} {M : Mat (Axes T I) K} {s : Session T I R K}
    {target fuel : ℕ}

theorem loop_bound (r : Ready z M target fuel s) (h : target ≤ N)
    (room : 2 * Fintype.card I < Fintype.card R) :
    loopTime z K (fuel,target,s) + 2000000*s.spent ≤
      2000000*(fuel*N + 4*N^2 + 1) := by
  have pos : 0 < N := size.pos
  unfold loopTime
  induction fuel generalizing s with
  | zero =>
    have := s.ceiling none (inl s)
    rw [repeatTime]
    omega
  | succ k ih =>
    rw [repeatTime]
    have price := (guardStep z K).le (target,s)
    rw [Nat.succ_mul k]
    simp only [guarded,guardTime] at price ⊢
    by_cases eq : s.round = target
    · simp only [if_pos eq] at price ⊢
      have := s.ceiling none (inl s)
      omega
    simp only [if_neg eq] at price ⊢
    have lt := lt_of_le_of_ne r.upper eq
    have act := r.toGood.action room
    have cost := step_bound r.toGood (lt.trans_le h) room
    have low : 0 < s.effort (z.scan s) (z.step s) := by
      unfold Session.effort
      omega
    cases e : z.step s with
    | inl u =>
      rw [e] at cost act low
      have inc := act.increase
      have tail := ih (r.next lt act)
      dsimp only at tail ⊢
      omega
    | inr w =>
      rw [e] at cost low
      have := s.ceiling (z.scan s) (inr w)
      dsimp only
      omega

end FastLDMI.HI.Code
