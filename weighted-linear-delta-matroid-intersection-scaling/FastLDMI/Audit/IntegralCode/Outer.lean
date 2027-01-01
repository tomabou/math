import FastLDMI.Audit.IntegralCode.Run
import FastLDMI.ReductionAudit.Pair

/-!
Four signed-integer programs for the actual reduction. The caller
supplies no integer witness and no bound on the intermediate cells.
The successful and the unsuccessful branches use the same output
and event tape as the original `Whole.outer`.
-/

namespace FastLDMI.IntegralCode
open LDMI Envelope Reduction Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 280000

variable {K A B C D E X S : Type} [Field K] [DecidableEq K]
  {L m n x y : ℕ} {z : K → Bool}
  {P : Scaling.Routines X S m}
  {f : A → E × B} {g : E × C → D}
  {p : Code (arithmetic K ℚ) f} {q : Code (arithmetic K ℚ) g}

theorem splice_iff (h : ZeroOracle z) {a : A} {r : D} {l : Whole.Tape P}
    {middle original : Whole.Route P B C}
    (i : ReductionAudit.Safe L p a)
    (o : ∀ u, ReductionAudit.Safe L q ((f a).1,u))
    (e : ∀ u t, middle (f a).2 u t ↔ original (f a).2 u t) :
    Whole.splice (compile (signed z) p).2 (compile (signed z) q).2 middle a r l ↔
      Whole.splice p q original a r l := by
  unfold Whole.splice
  refine exists_congr fun b => exists_congr fun v => exists_congr fun t =>
    exists_congr fun d => ?_
  rw [exec_iff h i b]
  apply and_congr_right
  intro run
  rw [ReductionAudit.value run,e v t,exec_iff h (o v) d]

/-- The input arrays are retained. The weight cells use the same
signed-scalar representation as the operations. -/
def input (J : IntegerInput n x y K) : Instance n x y K ℚ :=
  ⟨J.left,J.tl,J.right,J.tr,fun i => slot (J.w i)⟩

omit [Field K] [DecidableEq K] in
theorem input_cell (J : IntegerInput n x y K) (i : Fin n) :
    ((input J).w i).num = J.w i ∧ ((input J).w i).den = 1 :=
  ⟨rfl,rfl⟩

/-- An integer one from the existing five-event prologue. -/
def injectOne (r : Whole.Route P (ℚ × A) B) : Whole.Route P A B :=
  fun x y l =>
    let a := Scaling.DigitSteps.eval (Signed.one A) x
    ∃ j, r (slot a.value.1,a.value.2) y j ∧
      l = Whole.inner (Scaling.DigitSteps.embed P a.log ++ [.unit .pass]) ++ j

theorem injectOne_eq (r : Whole.Route P (ℚ × A) B) :
    injectOne r = Whole.withOne r := rfl

def parity (z : K → Bool) (v : Backend n x y K) :
    Whole.Route (calls v) (Parity n x y K) (Selection n x y) :=
  let w := shape K n x y
  injectOne (Whole.splice (compile (signed z) w.prepare.code).2
    (compile (signed z) w.finish.code).2
      (Whole.feed (Whole.script (Whole.reservedScript v))))

def outer (z : K → Bool) (v : Backend n x y K) :
    Whole.Route (calls v) (IntegerInput n x y K) (LDMI.Result n x y) :=
  fun J => Whole.splice (compile (signed z) (front K n x y)).2
    (compile (signed z) (back K n x y)).2 (parity z v) (input J)

variable {v : Backend n x y K} {J : IntegerInput n x y K}

/-- Bound the actual signed opcode operands at each stage on the public
input. The middle inequalities are universal over decoded answers. -/
theorem signed_stages (h : ZeroOracle z) (g : IsSkew J) :
    let L := ReductionAudit.ceiling (inputSize n x y) (maxWeight J)
    let w := shape K n x y
    ReductionAudit.Safe L (compile (signed z) (front K n x y)).2 (input J) ∧
    ReductionAudit.Safe L (compile (signed z) w.prepare.code).2 (slot 1,problem J) ∧
    (∀ u, ReductionAudit.Safe L (compile (signed z) w.finish.code).2 u) ∧
    (∀ s, ReductionAudit.Safe L (compile (signed z) (back K n x y)).2
      (Skew.augment (input J),s)) := by
  obtain ⟨a,b,c,d⟩ := ReductionAudit.stages g
  dsimp only
  rw [slot_int,Int.cast_one]
  exact ⟨safe h a,safe h b,fun u => safe h (c u),fun u => safe h (d u)⟩

/-- The slots written by the signed preprocessing code can be read by
`Whole.feed` in place. No conversion or separately supplied array. -/
theorem emit_slots (h : ZeroOracle z) (g : IsSkew J)
    {a : Execution (Whole.FrontOutput n x y K)}
    (r : (compile (signed z) (shape K n x y).prepare.code).2.Exec (1,problem J) a) :
    let b := Whole.payload a.value.2
    a.value.2 = (b.1,slot b.2.1,fun i => slot (b.2.2 i)) ∧
      b.1 = matrix (problem J) ∧ b.2.1 = dim n x y ∧
        ValidInput b.1 b.2.2 (1 + dim n x y * maxWeight J) := by
  obtain ⟨_,p,_,_⟩ := ReductionAudit.stages g
  have t : (shape K n x y).prepare.code.Exec (1,problem J) a :=
    (exec_iff h p a).mp r
  exact Whole.prep_slots (valid g) t

theorem parity_iff (h : ZeroOracle z) (g : IsSkew J) (u : Selection n x y)
    (l : Whole.Tape (calls v)) :
    parity z v (problem J) u l ↔ Whole.pass v (problem J) u l := by
  obtain ⟨_,a,b,_⟩ := ReductionAudit.stages g
  unfold parity Whole.pass
  rw [injectOne_eq]
  unfold Whole.withOne
  dsimp only
  refine exists_congr fun t => and_congr_left fun _ => ?_
  have e : ((Scaling.DigitSteps.eval (Signed.one _) (problem J)).value.1 : ℚ) = 1 := by
    rw [(Scaling.DigitSteps.eval_spec _ _).1]
    exact Int.cast_one
  rw [e]
  exact splice_iff h a (fun _ => b _) (fun _ _ => Iff.rfl)

theorem outer_iff (h : ZeroOracle z) (g : IsSkew J) (s : LDMI.Result n x y)
    (l : Whole.Tape (calls v)) :
    outer z v J s l ↔ Whole.outer v J s l := by
  obtain ⟨a,_,_,b⟩ := ReductionAudit.stages g
  exact splice_iff h a b (parity_iff h g)

end
end FastLDMI.IntegralCode
