import NR15.Flag.Cascade
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Cascade
open NR53 NR15.Run NR15.Run.Flow
variable {F X : Type} [Field F] [DecidableEq F]
    {o t n k l r : ℕ} {G G' : Grid F} {x y z : X} {a b c d : ℝ}
variable {s : List (Frame F)} {i : Frame F} {p q : State F X}
    {f : Act F X} {g : Update F X}


variable {V W Y Z : Type}

def component (read : V → W) (do₀ : Row W Y) (put : V × Y → Z) : Row V Z :=
  fun p q a => 1 ≤ a ∧ ∃ y, do₀ (read p) y a ∧ put (p,y) = q

theorem pay_component (read : V → W) (do₀ : Row W Y) (put : V × Y → Z)
    (r : Fixed F read) (w : Bill F do₀) (d : Fixed F put) :
    Bill F (component read do₀ put) := by
  apply Bill.uniform
  intro I a b T e
  have v : Budget T := fun i => (e i).1
  choose y m using fun i => (e i).2
  exact (Paid.input.pair ((r.paid a v).seq (w.paid (b:=y) (fun i => (m i).1)))).seq
    ((d.paid (fun i => (a i,y i)) v).congr fun i => (m i).2)

def descend (p : State F X) :=
  if (top p).2.2.1 = 0 then (p.1,pop p) else split p
def skipped (F X : Type) [Field F] : Row (State F X) (State F X) :=
  fun p q a => 1 ≤ a ∧ descend p = q
def below (f : Act F X) (g : Update F X) : Row (State F X) (State F X) :=
  fun p q a => Step f g p q a ∧ (top p).1 = false

theorem lower (v : Bill F f) : Bill F (below f g) := by
  apply Bill.by_flag (fun p => decide ((top p).2.2.1 = 1)) (by circuit)
    (pay_component ask f (fun i => (i.2,pop i.1)) (by circuit) v (by circuit))
    (Bill.fit descend (by circuit) (P:=skipped F X) (fun h => ⟨h.2,h.1⟩))
  rintro p q a ⟨w,b⟩
  refine ⟨w.on.2,?_,?_⟩
  · intro h
    cases w with
    | nil => simp [call] at h
    | @one o G x out a s y k =>
      refine ⟨k,out,?_,?_⟩
      · rw [ask,top_stack];exact y
      dsimp only
      rw [pop_stack];rfl
    | fork o G x s u =>
      simp only [top_stack,call,decide_eq_true_eq] at h
      omega
    | bridge => simp [hand] at b
  intro h
  refine ⟨w.on.2,?_⟩
  cases w with
  | nil => rw [descend,top_stack,pop_stack];rfl
  | one => simp [call] at h
  | fork o G x s u =>
    simp only [descend,top_stack,call,ite_eq_right (Nat.zero_lt_of_lt u).ne',split,pop_stack]
    rfl
  | bridge => simp [hand] at b

theorem step (v : Bill F f) (u : Bill F g) : Bill F (Step f g) := by
  apply Bill.by_flag (fun p => (top p).1) (by circuit)
    (pay_component ask g (fun i => reply i.1 i.2) (by circuit) u (by circuit))
    (lower v)
  intro p q a w
  refine ⟨w.on.2,?_,fun b => ⟨w,Bool.eq_false_iff.mpr b⟩⟩
  intro h
  cases w with
  | nil => simp [call] at h
  | one => simp [call] at h
  | fork => simp [call] at h
  | @bridge o t G out x a s y k =>
    refine ⟨k,out,?_,?_⟩
    · rw [ask,top_stack];exact y
    dsimp only
    simp only [reply,top_stack,pop_stack]
    rfl
end NR15.Flag.Aux.Cascade
