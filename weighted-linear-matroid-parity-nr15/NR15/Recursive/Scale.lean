import NR15.Recursive.Known

/-!
Run the finite sequence of signed frames against the same digit procedure.
At each frame a new physical representative is supplied by the computation.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Recursive.Known
open NR53 NR53.Phase Finset Digit
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ} (z : Known F)

def Good (j : ℕ) (a : Carry F) : Prop :=
  (j = 0 → a = z.initial) ∧ Invariant (z.atFrame j) a ∧ Recorded (z.atFrame j) a

def stage (k : ℕ) (h : k < z.length) (a : Carry F) (p : z.Good k a) : Stage F where
  x := z.atFrame (k+1)
  a := a
  previous := currentCost (z.atFrame k) a
  pos := z.pos
  stamp := p.2.1
  compact := p.2.2.1
  length := p.2.2.2
  lo := fun i => (z.gap k h a p.1 i).1
  hi := fun i => (z.gap k h a p.1 i).2

variable (s : Passes F σ)

def carried : (j : ℕ) → {a : Carry F // j ≤ z.length → z.Good j a}
  | 0 => ⟨z.initial,fun _ => ⟨fun _ => rfl,z.at_start⟩⟩
  | j+1 =>
    let a := carried j
    if h : j < z.length then
      let t := z.stage j h a.val (a.property h.le)
      ⟨s.next t,fun _ => ⟨fun g => False.elim (Nat.succ_ne_zero _ g),s.valid t⟩⟩
    else ⟨a.val,fun l => False.elim (h l)⟩

def current (k : ℕ) := (z.carried s k).val
def result := z.current s z.length

theorem holds {k : ℕ} (p : k ≤ z.length) : z.Good k (z.current s k) :=
  (z.carried s k).property p

theorem valid :
    Invariant (z.atFrame z.length) (z.result s) ∧ Recorded (z.atFrame z.length) (z.result s) :=
  (z.holds s le_rfl).2

theorem attained :
    Stamp z.data.matrix (markedCost (scaled z.data.rows z.data.weight)
      (z.data.decode (z.result s).2.1)) (z.data.decode (z.result s).1)
      (physical z.data (z.result s)) (prices z.data (z.result s)) := by
  have h := (z.valid s).1
  unfold Invariant at h
  rw [z.finish] at h
  exact h

theorem best : BestBasis z.data.matrix z.data.weight (z.data.decode (z.result s).1) := by
  obtain ⟨b,h⟩ := (z.attained s).optimal
  refine ⟨b,fun J d => round_exact (r:=z.data.rows)
    (z:=fun i => decide (i ∈ z.data.decode (z.result s).2.1)) ?_ (h J d)⟩
  have := b.2
  omega

theorem fixed_basis (only : ∀ J, CompletePairs z.data.matrix J → J = z.data.decode z.basis)
    {k : ℕ} (hk : k ≤ z.length) :
    z.data.decode (z.current s k).1 = z.data.decode z.basis :=
  only _ (Stamp.basis (z.holds s hk).2.1)

def step (j : Tick (length (F:=F))) : Stage F :=
  j.1.stage j.2.val j.2.isLt (j.1.current s j.2.val) (j.1.holds s j.2.isLt.le)

theorem first : z.current s 0 = z.initial := by rw [current,carried]

theorem advance (j : Tick (length (F:=F))) :
    j.1.current s (j.2.val+1) = s.next (step s j) := by
  rw [current,carried,dite_eq_left j.2.isLt]
  rfl

end NR15.Recursive.Known
