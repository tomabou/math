import NR15.Flag.JournalTick

/-! One complete turn at its actual nonuniform amortized cost. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}
open scoped Classical
variable {e : Bool} {x : Book F} {r q : ℕ} {mass : ℕ → ℕ} {G : Grid F}
variable {a : ι → Turn F} {N R C : ι → ℕ} {M : ι → ℕ → ℕ}

theorem paid_turn (d : 0 < δ) (u : ∀ i, Permit (a i).1.1 (N i) (R i) (C i) (M i)) :
    Paid F a (turn ∘ a)
      (fun i => hour δ (a i).1.1 (N i) (R i) (C i) (M i) (a i).1.2.1 (a i).1.2.2) := by
  let Y := fun i => (a i).1.1
  let n := fun i => limit (Y i)
  let T := fun i => hour δ (Y i) (N i) (R i) (C i) (M i) (a i).1.2.1 (a i).1.2.2
  let U := fun i j => price δ (Y i) (N i) (R i) (C i) (M i) (a i).1.2.1 (a i).1.2.2 (2^j)
  have t : Budget T := fun i => hour_one
  have b (i j) : 1 ≤ U i j := price_one (by positivity)
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have l := (Fixed.var.fst.fst.fst.fst.fst.asInt.paid a t).seq
    (NR53.paid_log F (fun i => depth (Y i)) t (fun i =>
      (Nat.cast_le.mpr (Nat.le_succ _)).trans limit_le))
  refine Paid.snd (Paid.amortized (n:=n) (s:=fun i => passes (a i)) (U:=U)
    t (fun i j _ => b i j) 1 (by intro i; rw [Nat.cast_one,one_mul]; exact le_rfl)
    (l.thenFixed (Fixed.var.inc (Fixed.num 1)) t) ((Fixed.num 1).paid a t |>.pair p.snd) ?_)
  let z := fun j : Tick n => ((a j.1,j.2.val),passes (a j.1) j.2.val)
  have h := Paid.input (F:=F) (a:=z) (T:=fun j => U j.1 j.2.val)
  have f := h.fst.fst.fst.pair h.snd
  have y := paid_tick (a:=fun j : Tick n => ((a j.1).1,passes (a j.1) j.2.val))
    (N:=fun j => N j.1) (R:=fun j => R j.1) (C:=fun j => C j.1) (M:=fun j => M j.1)
    d (fun j => u j.1) (fun _ => by rw [rises]; positivity)
  apply f.seq
  apply y.mono
  intro j
  dsimp only [U,Y]
  rw [rises]

end NR15.Flag.Journal
