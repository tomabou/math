import WLMI.PivotBits.Affine
import WLMI.Fallback.TraceCost

/-!
# Field scalars and the inner walk of the deterministic solver

There is no premise on the proposed predecessor edges. The invariant is
the existence of two pivot histories starting at the supplied tables.
These histories are independent of all weight and label arguments.
-/
noncomputable section
namespace WLMI.PivotBits.Solver
open WLMI.Model WLMI.Height
variable {K X Y : Type} [Field K] {r n b t : ℕ} {g : Gauge K}
    {D F A : Tab K r n} {S : Pair K r n}

/-- All nontrivial scalar expressions in the implementation of one pivot.
This includes the unselected branch of its entry formula. -/
inductive Terms (A : Tab K r n) (i : Fin r) (e : Fin n) : K → Prop
  | read (u f) : Terms A i e (A u f)
  | reciprocal : Terms A i e (A i e)⁻¹
  | divide (f) : Terms A i e (A i f / A i e)
  | multiply (u f) : Terms A i e (A u e * (A i f / A i e))
  | negate (u f) : Terms A i e (-(A u e * (A i f / A i e)))
  | subtract (u f) : Terms A i e (A u f - A u e * (A i f / A i e))
  | result (u f) : Terms A i e (pivot A i e u f)

def pivotBudget (g : Gauge K) (b : ℕ) := b+3*(b+b+g.loss+g.loss+1)

theorem terms (h : Table g (Matrix.of A) b) (i : Fin r) (e : Fin n) :
    Joint g (Terms A i e) (pivotBudget g b) := by
  let R := Cells (Matrix.of A)
  let C := PivotCoeffs (Matrix.of A) i e
  have hr (u f) : Gate R C 0 (A u f) := .read ⟨u,f,rfl⟩
  have hi : C (A i e)⁻¹ := .inr rfl
  have hd (f) : Gate R C 1 (A i f / A i e) := by
    rw [div_eq_mul_inv,mul_comm]
    exact (hr i f).mul hi
  have hm (u f) : Gate R C 2 (A u e * (A i f / A i e)) :=
    (hd f).mul (.inl ⟨u,e,rfl⟩)
  have hs (u f) : Gate R C 3 (A u f - A u e * (A i f / A i e)) := by
    rw [sub_eq_add_neg]
    exact (hr u f).pad.pad.add (hm u f).neg
  unfold pivotBudget
  apply ((joint_cells _).mpr h).advance (t:=3) (pivotCoeffs h i e)
  intro x hx
  cases hx with
  | read u f => exact (hr u f).pad.pad.pad
  | reciprocal => exact (Gate.param hi).pad.pad
  | divide f => exact (hd f).pad.pad
  | multiply u f => exact (hm u f).pad
  | negate u f => exact (hm u f).neg.pad
  | subtract u f => exact hs u f
  | result u f =>
    rw [pivot]
    split
    · exact (hd f).pad.pad
    · exact hs u f

def Tables (g : Gauge K) (S : Pair K r n) (b : ℕ) :=
  Table g (Matrix.of S.1.1) b ∧ Table g (Matrix.of S.2.1) b

def From (D F : Tab K r n) (S : Pair K r n) :=
  Trace (Matrix.of D) (Matrix.of S.1.1) ∧ Trace (Matrix.of F) (Matrix.of S.2.1)

theorem From.height (h : From D F S) (hd : Table g (Matrix.of D) b)
    (hf : Table g (Matrix.of F) b) : Tables g S (budget g r b) := by
  simpa only [Tables,Fintype.card_fin] using And.intro (h.1.bound hd) (h.2.bound hf)

theorem From.replace (h : From D F S) (i j : Fin r) (e : Fin n) (a c : Lab r n) :
    From D F (change S i j e a c) :=
  ⟨h.1.total i e,h.2.total j e⟩

theorem From.move (h : From D F S) (pr : Prev r n) (j : Fin r) :
    From D F (Sum.elim Prod.fst id (WLMI.move pr (S,j))) := by
  unfold WLMI.move
  dsimp only
  split
  · exact h
  split
  · exact h.replace _ _ _ _ _
  split
  · exact h
  · exact h.replace _ _ _ _ _

/-- All iterations entered from a given starting state. Omitting the fuel
also covers every prefix of a stopped evaluation. -/
inductive Reached (f : X → X ⊕ Y) (x : X) : X → Prop
  | initial : Reached f x x
  | more {y z} (h : Reached f x y) (he : f y = .inl z) : Reached f x z

theorem Reached.invariant {f : X → X ⊕ Y} {x y : X} {P : X → Prop}
    (h : Reached f x y) (hx : P x)
    (hs : ∀ u v, P u → f u = .inl v → P v) : P y := by
  induction h with
  | initial => exact hx
  | more _ he ih => exact hs _ _ ih he

theorem finish {f : X → X ⊕ Y} {x : X} {y : Y} (he : loop f t x = Option.some y) :
    ∃ z, Reached f x z ∧ f z = .inr y := by
  have go {m : ℕ} {u : X} (h : Reached f x u) (hz : loop f m u = Option.some y) :
      ∃ z, Reached f x z ∧ f z = .inr y := by
    induction m generalizing u with
    | zero => contradiction
    | succ m ih =>
      rw [loop] at hz
      cases hv : f u with
      | inl v =>
        rw [hv] at hz
        exact ih (h.more hv) hz
      | inr v =>
        rw [hv] at hz
        cases hz
        exact ⟨u,h,hv⟩
  exact go .initial he

theorem From.walk {pr : Prev r n} {j : Fin r} {u : Pair K r n × Fin r}
    (h : From D F S) (hu : Reached (WLMI.move pr) (S,j) u) : From D F u.1 := by
  apply hu.invariant (P:=fun x => From D F x.1) h
  intro a b ha he
  have hw := ha.move pr a.2
  rw [show WLMI.move pr (a.1,a.2) = _ from he] at hw
  exact hw

theorem From.arrive {pr : Prev r n} {j : Fin r} {V : Pair K r n}
    (h : From D F S) (he : loop (WLMI.move pr) t (S,j) = Option.some V) :
    From D F V := by
  obtain ⟨z,hz,he⟩ := finish he
  have hw := (h.walk hz).move pr z.2
  rw [show WLMI.move pr (z.1,z.2) = _ from he] at hw
  exact hw

variable [DecidableEq K]

def result {f : X → Y} (p : Build K f t) (x : X) := (p.program.run x).1
theorem result_eq {f : X → Y} (p : Build K f t) (x : X) : result p x = f x := (p.spec x).1

theorem move_run (h : From D F S) (pr : Prev r n) (j : Fin r) :
    From D F (Sum.elim Prod.fst id (result Build.moveCode (pr,S,j))) := by
  rw [result_eq]
  exact h.move pr j

theorem pivot_run (ha : Table g (Matrix.of A) b) (i : Fin r) (e : Fin n)
    (u : Fin r) (f : Fin n) :
    Joint g (Terms A i e) (pivotBudget g b) ∧
    Terms A i e (result Build.pivotEntry (A,i,e,u,f)) := by
  rw [result_eq]
  exact ⟨terms ha i e,.result u f⟩

end WLMI.PivotBits.Solver
