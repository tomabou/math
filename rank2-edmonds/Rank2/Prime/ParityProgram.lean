import Rank2.Prime.ParityInitial
import Rank2.Prime.ParityDyadic

/-! Append the parity computation to a primal rank witness. The mask is paired
with its indicator, so the actual realizing coordinates need no field decoding. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset Code Run Internal Pencil Primal

variable {n p m r : ℕ} {K L : Type} [Field K] [Field L]
    {a : Data n n m K} {s : Support m} {x : Fin m → K}
    {y : Primal.Report n n m} [DecidableEq K] {g : Gauge K}
    {N w t C G b h d : ℕ}
    {E : Gear n m} {q : Decide (Fin m)} {k : ℕ} {P : Polynomial ℕ}

def writeAnswer (n m : ℕ) : Code (Both (Entry n m) (Mask m)) (Primal.Tuple n n m) :=
  let r := (.seq .fst (.seq .snd (.seq .fst .fst)) : Code (Both (Entry n m) (Mask m)) Index)
  let I := .seq .fst (namedRows n m)
  .pair (.pair r (.pair .snd (.pair I I)))
    (.tab fun i => .cond (.atIdx .snd i) (.lit true) (.lit false))

def attempt (E : Gear n m) (q : Decide (Fin m)) : Primal.Post n n m :=
  ((Code.pair (panelCode E) (.seq .snd .snd)).seq q).keep (writeAnswer n m)

def program (E : Gear n m) (q : Decide (Fin m)) : Primal.Post n n m :=
  .cond (.seq .fst (check n m)) (attempt E q) .snd

def attemptW (N w t k : ℕ) := 189*(N*N)+4*w+t+k
def attemptH (N C G b : ℕ) (P : Polynomial ℕ) :=
  panelH N C G b + P.eval (N+(b+Primal.formH N C b+2)) + 2
def programW (N w t k : ℕ) := 238*(N*N)+4*w+t+k
def programH (N C G b : ℕ) (P : Polynomial ℕ) := 2*b+3+attemptH N C G b P

theorem writeAnswer_ok (g : Gauge K) (a : Data n n m K) (y : Report n n m) (x : Fin m → K)
    (s : Support m) : Meets ((writeAnswer n m).run (height g) ((a,y,x),s))
      (revised y s,switch s) (6*m) 2 := by
  let r := (.seq .fst (.seq .snd (.seq .fst .fst)) : Code (Both (Entry n m) (Mask m)) Index)
  let I := (.seq .fst (namedRows n m) : Code (Both (Entry n m) (Mask m)) (Mask n))
  have hi : Meets ((.pair r (.pair .snd (.pair I I)) :
      Code (Both (Entry n m) (Mask m)) (Record n n m)).run (height g) ((a,y,x),s))
      (revised y s) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hb (i : Fin m) : Meets ((.cond (.atIdx .snd i) (.lit true) (.lit false) :
      Code (Both (Entry n m) (Mask m)) Scalar).run (height g) ((a,y,x),s)) (switch s i) 4 2 := by
    cases he : s i <;>
      simp [Meets,switch,Code.run,Code.atIdx,Run.step,Run.bind,Run.pure,he,height_zero,height_one]
  exact (pair_meets hi (Code.tab_meets hb)).weaken (by simp;omega) (by omega)

theorem attempt_ok (hE : Ready E N w t C G) (hn : n + 2*m ≤ N)
    (hs : ∀ b, Solves q k N b (P.eval (N+b)))
    (ha : InputBound g b a) (hx : Stage.Bounded g b x) (hq : Quick.realizes a y x)
    (hf : Form a) :
    ∃ z t', Meets ((attempt E q).run (height g) (a,y,x)) (z,t')
        (attemptW N w t k) (attemptH N C G b P) ∧ Answer a z := by
  have hv := panelCode_ok hE ha hx (focus_ok hf hq).1
  have hm := eval_ok hE ha hx y
  have hp := start hf hq ha.2.1 hx hm.low hn
  obtain ⟨s,hr,hd⟩ := hs _ K g _ _ hp
  have hc : Meets ((.seq .snd .snd : Code (Entry n m) (Point m)).run (height g) (a,y,x))
      x 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have he := Code.seq_meets (pair_meets hv.run hc) hr
  refine ⟨_,_,(keep_meets he (writeAnswer_ok g a y x s)).weaken ?_ ?_,finish hf hq hd⟩
  · unfold attemptW
    have hj := Nat.le_mul_of_pos_left N hE.base.hn
    omega
  · unfold attemptH
    omega

theorem program_ok (hE : Ready E N w t C G) (hn : n + 2*m ≤ N)
    (hs : ∀ b, Solves q k N b (P.eval (N+b)))
    (ha : InputBound g b a) (hx : Stage.Bounded g b x) (hq : Quick.realizes a y x) :
    ∃ z t', Meets ((program E q).run (height g) (a,y,x)) (z,t')
      (programW N w t k) (programH N C G b P) ∧ Completed a z := by
  obtain ⟨f,hf,h₀⟩ := check_ok ha hE.base.hn (by omega) (by omega)
  have hl : Meets ((.fst : Code (Entry n m) (Data n n m)).run (height g) (a,y,x))
      a 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht := Code.seq_meets hl hf
  have hw : 0+48*(N*N)+(1+attemptW N w t k) ≤ programW N w t k := by
    have hi := Nat.mul_pos hE.base.hn hE.base.hn
    unfold attemptW programW
    omega
  have hh : max (max 0 (2*b+3)) (attemptH N C G b P) ≤ programH N C G b P := by
    unfold programH; omega
  by_cases h : f = true
  · obtain ⟨z,t',hz,hz'⟩ := attempt_ok hE hn hs ha hx hq (h₀.mp h)
    refine ⟨z,t',Meets.weaken ?_ hw hh,hz'.completed⟩
    exact Code.cond_meets ht (by rw [ite_eq_left h];exact hz)
  · refine ⟨y,x,Meets.weaken ?_ hw hh,hq.1.1,?_⟩
    · apply Code.cond_meets ht
      rw [ite_eq_right h]
      exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
    · intro e hf
      cases e
      exact (h (h₀.mpr hf)).elim

end Rank2.Parity

