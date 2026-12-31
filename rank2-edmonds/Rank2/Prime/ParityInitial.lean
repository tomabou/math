import Rank2.Prime.ParityCheck
import Rank2.Prime.ParityMask
import Rank2.Forest.PrimalEvaluate

/-! Evaluate the full pencil once, form the padded principal inverse, and compute
the alternating starting panel with two rectangular products. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset Code Run Internal Pencil Primal

variable {n p m r : ℕ} {K L : Type} [Field K] [Field L]
    {a : Data n n m K} {s : Support m} {x : Fin m → K}
    {y : Primal.Report n n m} [DecidableEq K] {g : Gauge K}
    {N w t C G b h d : ℕ}

abbrev Entry (n m : ℕ) := Both (Data n n m) (Primal.Tuple n n m)

structure Gear (n m : ℕ) where
  base : Primal.Tools n n m
  left : MM.Product (Line m) (Fin n) (Fin n)
  right : MM.Product (Line m) (Line m) (Fin n)

structure Ready (E : Gear n m) (N w t C G : ℕ) : Prop where
  base : Primal.Ready E.base N w t C G
  left : MM.Valid E.left w C
  right : MM.Valid E.right w C

variable {E : Gear n m}

def dataAndPoint (n m : ℕ) : Code (Entry n m) (Primal.Task n n m) :=
  .pair .fst (.pair (.seq .snd (.seq .fst (.seq .snd .fst))) (.seq .snd .snd))

def namedRows (n m : ℕ) : Code (Entry n m) (Mask n) :=
  .seq .snd (.seq .fst (.seq .snd (.seq .snd .fst)))

def rowsCode (n m : ℕ) : Code (Entry n m) (Mat (Fin n) (Line m)) :=
  .call (maskedRows _ _) (.matrix fun i q => .get
    (.atIdx (.seq .fst (.seq .snd .fst)) q.1) i q.2) (namedRows n m)

def pivotCode (E : Gear n m) : Code (Entry n m) (Rect n n) :=
  .call (padded _) ((dataAndPoint n m).seq (Primal.form E.base)) (namedRows n m)

def panelCode (E : Gear n m) : Code (Entry n m) (Square (Fin m)) :=
  let P := ((pivotCode E).seq E.base.elim).seq .snd
  let V := rowsCode n m
  .call E.right (.call E.left (V.seq .tr) P) V

def panelH (N C G b : ℕ) :=
  prodH N C (prodH N C (b+2) (solveH N G (Primal.formH N C b + 2))) (b+2)

theorem namedRows_ok (g : Gauge K) (a : Data n n m K) (y : Report n n m) (x : Fin m → K) :
    Cost g (namedRows n m) (a,y,x) y.2.2.1 0 0 := ⟨⟨rfl,le_rfl,le_rfl⟩,fun _ => trivial⟩

theorem rowsCode_ok (hE : Ready E N w t C G) (ha : InputBound g b a)
    (y : Report n n m) (x : Fin m → K) :
    Cost g (rowsCode n m) (a,y,x) (proj y.2.2.1 * u a : Matrix (Fin n) (Line m) K)
      (26*(N*N)) (b+2) := by
  have hu : Cost g (.matrix fun i q => .get (.atIdx (.seq .fst (.seq .snd .fst)) q.1)
      i q.2 : Code (Entry n m) (Mat (Fin n) (Line m))) (a,y,x) (u a) (13*(N*N)) b := by
    refine Cost.weaken (Cost.matrix (w:=6) fun i q => ?_)
      (Code.area hE.base.hn hE.base.hi hE.base.hm (by decide)) le_rfl
    exact ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha.2.1 i q⟩
  have hr := masked_ok ha.2.1 y.2.2.1 hE.base.hn hE.base.hi hE.base.hm
  exact (hu.call (namedRows_ok ..) hr).weaken (by omega) (by omega)

theorem eval_ok (hE : Ready E N w t C G) (ha : InputBound g b a)
    (hx : Stage.Bounded g b x) (y : Report n n m) :
    Cost g ((dataAndPoint n m).seq (Primal.form E.base)) (a,y,x)
      (atPoint a (Support.all m) x) (104*(N*N)+2*w) (Primal.formH N C b) := by
  have hl : Meets ((dataAndPoint n m).run (height g) (a,y,x)) (a,y.2.1,x) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hm := Primal.form_ok ha hx hE.base y.2.1
  exact ⟨(Code.seq_meets hl hm.run).weaken (by omega) (by omega),hm.low⟩

theorem pivotCode_ok (hE : Ready E N w t C G) (ha : InputBound g b a)
    (hx : Stage.Bounded g b x) (y : Report n n m) :
    Cost g (pivotCode E) (a,y,x) (focus a y x) (118*(N*N)+2*w) (Primal.formH N C b + 2) := by
  have hm := eval_ok hE ha hx y
  have hr := padded_ok hm.low y.2.2.1 hE.base.hn hE.base.hi
  exact (hm.call (namedRows_ok ..) hr).weaken (by omega) (by omega)

theorem panelCode_ok (hE : Ready E N w t C G) (ha : InputBound g b a)
    (hx : Stage.Bounded g b x) (hd : (focus a y x).det ≠ 0) :
    Cost g (panelCode E) (a,y,x) (panel a y x) (183*(N*N)+4*w+t) (panelH N C G b) := by
  let V := proj y.2.2.1 * u a
  have hP := invert_cost (pivotCode_ok hE ha hx y) hE.base.elim hE.base.hi hd
  have hu := rowsCode_ok hE ha y x
  have hv : Cost g ((rowsCode n m).seq .tr) (a,y,x) Vᵀ (39*(N*N)) (b+2) :=
    ⟨(Code.seq_meets hu.run (Code.tr_meets g V hE.base.hn hE.base.hi hE.base.hm)).weaken
      (by omega) (by omega),fun i j => hu.low j i⟩
  have hp := hv.matMul hP hE.left hE.base.hm hE.base.hi hE.base.hi
  exact (hp.matMul hu hE.right hE.base.hm hE.base.hi hE.base.hm).weaken (by omega) le_rfl

end Rank2.Parity

