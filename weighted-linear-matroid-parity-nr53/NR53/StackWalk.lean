import NR53.StackPop
import NR53.SumCode

/-! A unary old frame is allowed. Count only pending frames on
parts that are not yet growing. A growing part cannot become
non-growing during this interval. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}

namespace Look
variable (w : Look R x P)
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)

include w

def debt (i : Fin n) :=
  if w.guide.stage.level i = 2 then 0 else (piles n x i).2.1
def dueCount := ∑ i, w.debt i

theorem depth (i : Fin n) (q : w.guide.stage.level i ≠ 2) :
    (w.stored i).2.1 = (piles n x i).2.1 := by
  have n : ¬ Save.Fused w.guide (w.guide.toHead i) :=
    fun r => q ((w.guide.stage.common i).symm.trans r.1)
  rw [stored,Save.record,ite_eq_right n,Save.update,ite_eq_right q]
  split <;> rfl

theorem shortening (i : Fin n) (q : w.opening (w.parts.ofAxis i)) :
    w.guide.stage.level i = 1 :=
  (w.guide.stage.common i).symm.trans q.1

include v

theorem grows (i : Fin n) (e : w.guide.stage.level i = 2) :
    v.guide.stage.level i = 2 := by
  have l := v.guide.stage.max i
  by_contra a
  have u := (w.arrives.joins v.prefer).locked i (by omega)
  have n : ¬w.opening (w.parts.ofAxis i) := fun y => by
    have := w.shortening i y;omega
  have h : w.reveals.children.level i = 2 := (ite_eq_right n).trans e
  omega

theorem drops (i : Fin n) :
    v.debt i ≤ w.debt i ∧ (w.opening (w.parts.ofAxis i) → v.debt i < w.debt i) := by
  by_cases e : w.guide.stage.level i = 2
  · have a := w.grows v i e
    simp only [debt,e,a,↓reduceIte,le_refl,true_and]
    intro h
    have := w.shortening i h
    omega
  have q : piles n (hopBack x) i = w.peel.pile i := w.registered.pop i
  unfold debt
  rw [ite_eq_right e,q,Peel.pile]
  by_cases a : w.opening (w.parts.ofAxis i)
  · have y := ((w.peel.valid _).popped a).points.exists_at i rfl
    simp only [ite_eq_left a,Pile.pop,w.depth i e] at *
    split <;> omega
  · simp only [ite_false,w.depth i e,a,false_implies,and_true]
    split <;> omega

theorem fewer : v.dueCount ≤ w.dueCount :=
  sum_le_sum (fun i _ => (w.drops v i).1)

theorem no_open (e : v.dueCount = w.dueCount) (k) : ¬w.opening k := by
  intro h
  have t : w.opening (w.parts.ofAxis (w.parts.hub k)) := by rw [w.parts.own]; exact h
  exact (ne_of_lt (sum_lt_sum (fun i _ => (w.drops v i).1)
    ⟨_,mem_univ _,(w.drops v _).2 t⟩)) e

end Look

/-! A bound independent of the numerical value of the time horizon.
The number of stored unary frames is explicitly included. -/
section

namespace Look
variable (w : Look R x P)
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
include w

def score := (7*n*(n+1)+1)*w.dueCount + w.fuel

theorem ceiling : w.fuel ≤ 7*n*(n+1) := by
  simpa only [Fintype.card_fin] using
    (show w.fuel ≤ 7*Fintype.card (Fin n)*(Fintype.card (Fin n)+1) from Stages.Stage.ceiling)

include v

theorem strict (e : v.dueCount = w.dueCount) : v.fuel < w.fuel := by
  have l : elapsed x < leftTime x := Nat.sub_pos_iff_lt.mp v.positive
  have m : Scene (startHubs w.peel.hubs (climb x).1.1) w.peel.mat
      (w.peel.ray (w.guide.pullRow D.c)) (evalAt n (climb x).1.1.1.2) (x.1.1.2.1-elapsed x) :=
    v.state.root.scene
  conv at m => arg 4; rw [w.priced]
  change v.guide.stage.fuel (evalAt n (climb x).1.1.1.2) < _
  conv => lhs; arg 2; rw [w.priced]
  refine w.reveals.progress (w.peel.tight w.mid) w.endTime (w.peel.input w.mid)
    (w.peel.kept w.mid) w.release m v.prefer w.pos (w.event l)
    (fun k a => (w.no_open v e k a).elim) ?_ (w.trigger l)
  intro h
  obtain ⟨b,d⟩ := w.peel.identity (w.guide.pullRow D.c) h
  rw [b,d]
  exact Retains.outside .. 

theorem decrease : v.score < w.score := by
  unfold score
  rcases (w.fewer v).eq_or_lt with e|e
  · rw [e]
    exact Nat.add_lt_add_left (w.strict v e) _
  · have g := Nat.mul_le_mul_left (7*n*(n+1)+1) e
    rw [Nat.mul_succ] at g
    have := v.ceiling
    omega

end Look

def heightSum (x : Cabinet F) :=
  totalN x.1.1.1.1.1.1 (fun i => (x.2 i).2.1)

def timeCap (n a : ℕ) := (7*n*(n+1)+1)*(a+1)
def checks (x : Cabinet F) : ℕ :=
  let t := leftTime x
  t - (t - timeCap x.1.1.1.1.1.1 (heightSum x)) + 1

def conclude (x : Cabinet F) := tick^[checks x] x

theorem Look.bound (w : Look R x P) : min (leftTime x) w.score < checks x := by
  have m : w.dueCount ≤ heightSum x := by
    unfold heightSum
    rw [w.state.root.data.length]
    exact sum_le_sum (fun i _ => by unfold Look.debt piles;split; exact Nat.zero_le _; exact le_rfl)
  have a := Nat.mul_le_mul_left (7*n*(n+1)+1) m
  have b := w.ceiling
  rw [checks]
  rw [w.state.root.data.length,timeCap,Nat.mul_succ]
  unfold Look.score
  omega

end

/-! A finite execution with a shared trial-independent trace.
The counter is computed from the actual input stacks. -/
section
variable {x' : Cabinet F}

inductive Walk {F : Type} [Field F] [DecidableEq F] {n : ℕ} :
    {U H : Type} → [Fintype U] → {D : Family F (Fin n) U} →
    Hubs D H → Cabinet F → (H → FamilyOut F (Fin n)) → Cabinet F → Prop where
  | stop {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
      (a : Stacked R x P) (e : leftTime x = 0) : Walk R x P x
  | step {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x v : Cabinet F} {P : H → FamilyOut F (Fin n)}
      (w : Look R x P) (tail : Walk w.peel.hubs (hopBack x) w.peel.parts v) : Walk R x P v

theorem Walk.finished (j : Walk R x P x') :
    leftTime x' = 0 ∧ x'.1.2.1 = x.1.2.1 ∧ x'.1.1.1.1.1 = x.1.1.1.1.1 := by
  induction j with
  | stop _ e => exact ⟨e,rfl,rfl⟩
  | step _ _ ih => exact ih

theorem enough [Fintype H] (k : ℕ) (m : Stacked R x P)
    (b : ∀ w : Look R x P, min (leftTime x) w.score < k) :
    Walk R x P (tick^[k] x) := by
  induction k generalizing U H D R x P with
  | zero =>
    have e : leftTime x = 0 := by
      by_contra! n
      obtain ⟨w⟩ := m.inspect (Nat.pos_of_ne_zero n)
      exact Nat.not_lt_zero _ (b w)
    exact .stop m e
  | succ k ih =>
    by_cases e : leftTime x = 0
    · have q : tick x = x := ite_eq_left e
      rw [Function.iterate_fixed q]
      exact .stop m e
    obtain ⟨w⟩ := m.inspect (Nat.pos_of_ne_zero e)
    rw [Function.iterate_succ_apply,w.step]
    refine .step w (ih w.next ?_)
    intro v
    have l := w.decrease v
    have p := w.pos
    have g := b w
    rw [Look.spent]
    omega

theorem walk [Fintype H] (m : Stacked R x P) : Walk R x P (conclude x) :=
  enough _ m Look.bound

theorem Walk.transport (m : Walk R x P x') {k : ℕ} (l : k < x.1.2.1)
    {a : ℤ} (e : quote x.1.1 (trialRow n x.1 k) a) :
    ∃ b, quote x'.1.1 (trialRow n x'.1 k) b ∧
      Jump (fees R P (trialRow n x.1 k)) (leftTime x) a b := by
  induction m generalizing a with
  | stop z v =>
    refine ⟨a,e,le_rfl,?_,Or.inl (by simp [v])⟩
    rintro b ⟨d,z',u,m,q⟩
    exact (z.root.tariff.test e (m.bound (fun i _ => (z.saved.shape paint_odd).real i)).1).1 q
  | @step U H _ D R x y P w _ ih =>
    obtain ⟨b,g,t⟩ := w.quote_at e
    rw [← w.trial k l] at g
    obtain ⟨u,q,m⟩ := ih l g
    rw [w.trial k l,w.equal_fees,Look.spent] at m
    refine ⟨u,q,?_⟩
    have v := t.add m
    rwa [Nat.add_sub_of_le w.le] at v

end

end NR53.Front
