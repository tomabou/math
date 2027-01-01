import FastLDMI.Blocking.Machine

/-!
Initial state for the tower. A `List.finRange m` cursor denotes the
index zero in the interval of rows. Its tails are the remaining
intervals. All columns start at zero and have independent cursors.
-/

namespace FastLDMI.Blocking.Root
open MM

variable {K : Type} [Field K] [DecidableEq K] {n m : ℕ} {s : Shape n}

namespace Deck
open Term

def distinct : Term K Unit (Colours n) := tab snd
def cursors : Term K (List (Fin m)) (Tails m n) := tab fst

theorem distinct_work : (distinct (K := K) (n := n)).work = 4 + n*4 := by
  simp only [distinct,work,tab,snd,Atom.work,Code.work,loopCost]
  ring

theorem cursors_work : (cursors (K := K) (m := m) (n := n)).work = 4 + n*4 := by
  simp only [cursors,work,tab,fst,Atom.work,Code.work,loopCost]
  ring

theorem distinct_val : (distinct (K := K) (n := n)).val () = id := rfl
theorem cursors_val (l : List (Fin m)) :
    (cursors (K := K) (n := n)).val l = fun _ => l := rfl

def init : {n : ℕ} → (s : Shape n) → Web K s → Result (Deck K 0 s × s.Labels)
  | _,.base _,l => ⟨(.base l,()),1+1+2+1+2⟩
  | _,@Shape.step m s n,w =>
    let z := init s w.1
    let b := Buffer.start.run w.2
    let c := (distinct (K := K) (n := m)).run ()
    let t := (cursors (K := K) (m := m) (n := n)).run (List.finRange m)
    let a := Refresh.run b.value z.value.1.flags t.value
    ⟨(.step z.value.1 b.value a.value.1 a.value.2,(z.value.2,c.value)),
      1+2+1+z.cost+1+b.cost+1+c.cost+1+t.cost+3+a.cost+3+5+2+2⟩

theorem init_web (w : Web K s) : (init s w).value.1.web = w := by
  induction s with
  | base => rfl
  | step sh n ih =>
    simp only [init,web,ih,Term.run_eq,Buffer.start_val,Buffer.nil_value]
    rfl

theorem init_sound (w : Web K s) :
    (init s w).value.1.Sound (init s w).value.2 := by
  induction s with
  | base => exact trivial
  | step sh n ih =>
    simp only [init,Term.run_eq,Sound,distinct_val]
    exact ⟨ih w.1,Reach.initial _⟩

theorem init_valid (w : Web K s) : (init s w).value.1.Valid := by
  induction s with
  | base => exact trivial
  | step sh n ih =>
    simp only [init,Term.run_eq,Valid,cursors_val]
    refine ⟨ih w.1,?_,Refresh.live_val _ _ _⟩
    intro j
    rw [Refresh.tails_val]
    exact resume_ready (ih w.1).live cleared_start

theorem init_le (w : Web K s) : (init s w).cost ≤ 500*s.size^2 := by
  induction s with
  | base n =>
    simp only [init,Shape.size]
    have := Nat.pow_le_pow_left (show 1 ≤ n+1 from Nat.succ_pos n) 2
    omega
  | @step m sh n ih =>
    have prev := ih w.1
    have r := Refresh.run_le (Buffer.start.val w.2) (init sh w.1).value.1.flags
      (fun _ => List.finRange m) (P := 100) (by decide)
    have c : credit (fun _ : Fin n => List.finRange m) = n*m := by simp [credit]
    rw [c] at r
    simp only [init,Term.run_eq,distinct_work,cursors_work,cursors_val,Buffer.start_work,Shape.size]
    have := sh.width
    nlinarith

end Deck

namespace Machine

def init (s : Shape n) (w : Board K s) : Result (Machine K s) :=
  let x := Deck.init s w.1
  let y := Buffer.start.run w.2
  let z := (Deck.distinct (K := K) (n := n)).run ()
  ⟨⟨0,0,x.value.1,y.value,x.value.2,z.value⟩,1+x.cost+1+y.cost+1+z.cost+2+2+6⟩

theorem init_board (w : Board K s) : (init s w).value.board = w := by
  simp only [init,Term.run_eq,board,Deck.init_web,Buffer.start_val,Buffer.nil_value]

theorem init_safe {w : Board K s} (a : Skew w.2) : (init s w).value.Safe := by
  simp only [init,Term.run_eq,Buffer.start_val,Deck.distinct_val]
  refine ⟨le_rfl,Deck.init_valid _,?_,Deck.init_sound _,Reach.initial _,?_⟩
  · simpa only [Buffer.nil_value] using a
  · simp only [twice,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    exact Nat.mul_le_mul_left 2 (Shape.mass_le _)

theorem init_le (w : Board K s) : (init s w).cost ≤ 600*s.size^2 := by
  simp only [init,Term.run_eq,Buffer.start_work,Deck.distinct_work]
  have := Deck.init_le w.1
  have := s.width
  nlinarith

end Machine
end FastLDMI.Blocking.Root
