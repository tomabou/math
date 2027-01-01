import WLMI.ColorHeight.Factor
import WLMI.Circuits.GenLoop

/-!
# The allocation, not the requested count, bounds the conversion to a real

The expression is the padded counting loop used by `NatG.asReal`. Its real
counter is incremented by one or left alone. Neither a bound on its natural
parameter nor validity of the loop test is needed for the height bound.
-/
noncomputable section
namespace WLMI.ColorHeight
open History Twin WeightBits BodyHeight Design Journal
variable {N k : ℕ} {X : Ty}

def tallyStep (X : Ty) : Expr (X ⊗ₜ .nat ⊗ₜ .real) .real :=
  .seq (.pair (.seq (.seq (.atom .copy) (.atom .snd)) (.atom .snd)) (.atom .unit)) (.atom .plus)

def tally (a : Expr X .nat) : Expr X .real :=
  a.bounded (.atom .origin) (tallyStep X)

theorem Certified.tally {a : Expr X .nat} (ha : Certified a) :
    Certified (ColorHeight.tally a) := by
  unfold ColorHeight.tally
  refine ha.bounded (.atom trivial) ?_
  unfold tallyStep
  exact Certified.seq (Certified.pair
    (Certified.seq (Certified.seq (.atom trivial) (.atom trivial)) (.atom trivial)) (.atom trivial))
    (.atom trivial)

def Counts (m : ℕ) (x : V) : Prop := ∃ i : ℕ, i ≤ m ∧ x = .real i

theorem counted {f : Fin N → V → Journal V}
    (hf : ∀ (i : Fin N) (n : ℕ), Counts (n+1) (f i (.real n)).erase.eval.1)
    (m : ℕ) (h : m ≤ N) (n : ℕ) :
    Counts (n+m) (Journal.countdown f m h (.real n)).erase.eval.1 := by
  induction m generalizing n with
  | zero => exact ⟨n,le_rfl,rfl⟩
  | succ m ih =>
    rw [Journal.countdown,out_delay,result_bind]
    obtain ⟨j,hj,h⟩ := hf ⟨m,h⟩ n
    rw [h]
    obtain ⟨t,ht,e⟩ := ih (by omega) j
    exact ⟨t,by omega,e⟩

theorem step_result (h : 0 < N) (ι : Design.Name → Fin k) (x : V) :
    out (raw h ι (tallyStep X)) x = .real (x.snd.snd.snd.weight + 1) := by
  unfold tallyStep
  rw [out_op, raw_pair, out_pair, out_op, out_op]
  rfl

theorem cycle_snd (X : Ty) (N k : ℕ) (x : V) :
    (out (cycleTree X .real N k) x).snd.snd.snd = x.snd.snd := by
  change (out (.pair _ (.pair _ (.pair _ (.seq (.atom .snd) (.atom .snd))))) x).snd.snd.snd = _
  simp only [out_pair,out_seq,out_atom,Instruction.apply,Value.snd]

theorem out_tally (h : 0 < N) (ι : Design.Name → Fin k) (x : V) (a : Expr X .nat) :
    Counts N (out (raw h ι (tally a)) x) := by
  let b : Expr (X ⊗ₜ .nat ⊗ₜ .real) .bit :=
    .seq (.pair (.seq (.atom .fst) a) (.seq (.atom .snd) (.atom .fst))) (.atom .le)
  let stay : Expr (X ⊗ₜ .nat ⊗ₜ .real) .real := .seq (.atom .snd) (.atom .snd)
  let step := Twin.Tree.seq (cycleTree X .real N k) (raw h ι (.ite b stay (tallyStep X)))
  let f := fun (i : Fin N) (v : V) => observe step (.prod x (.prod (.nat i.val) v))
  have he : ∀ (i : Fin N) (n : ℕ), Counts (n+1) (f i (.real n)).erase.eval.1 := by
    intro i n
    change Counts _ (out (.seq _ (raw h ι (.ite b stay (tallyStep X)))) _)
    rw [out_seq,raw_ite,out_branch]
    split
    · refine ⟨n,Nat.le_succ _,?_⟩
      unfold stay
      rw [out_op,raw_atom,out_seq,out_atom,out_atom]
      exact cycle_snd X N k (.prod x (.prod (.nat i.val) (.real n)))
    · refine ⟨n+1,le_rfl,?_⟩
      rw [step_result,cycle_snd,Nat.cast_add,Nat.cast_one]
      rfl
  have g := counted he N le_rfl 0
  rw [zero_add,Nat.cast_zero] at g
  change Counts N (out (.fold N (raw h ι (Expr.atom (X:=X) .origin)) step) x)
  unfold out
  rw [observe,out_delay,Journal.fold,result_bind]
  exact g

theorem tally_on (a : Expr X .nat) (p : Design.Stage) (x : X.atStage p) :
    (tally a).on p x = (min p.N (a.on p x) : ℕ) := by
  unfold tally
  rw [Expr.bounded_on]
  change iterate (fun i (y : ℝ) => if a.on p x ≤ i then y else y+1) 0 p.N = _
  simpa only [Nat.cast_zero] using iterate_min (a.on p x) p.N (fun i => (i:ℝ)) (fun _ y => y+1)
    (by intro i _; simp)

theorem tally_integral (h : 0 < N) (ι : Design.Name → Fin k) (x : V) (a : Expr X .nat) :
    RealAt 1 N (out (raw h ι (tally a)) x).weight := by
  obtain ⟨i,hi,e⟩ := out_tally h ι x a
  rw [e]
  exact ⟨i, by simp [Value.weight], i, hi.trans (Nat.lt_two_pow_self.le), by simp⟩

theorem Multiplier.tally {a : Expr X .nat} (ha : Certified a) :
    Multiplier (ColorHeight.tally a) := by
  refine ⟨ha.tally,?_⟩
  intro N k h ι x
  obtain ⟨q,e,hq⟩ := integral (tally_integral h ι x a)
  exact ⟨q,e,hq.mono (by unfold budget; omega)⟩

end WLMI.ColorHeight
