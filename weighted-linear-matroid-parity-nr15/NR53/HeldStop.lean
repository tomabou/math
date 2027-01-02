import NR53.HeldRay
import NR53.Front
import NR53.HeldPrices

/-! An alternating query uses one existing rectangular cell or zero, including when the later axis is on the row side. The ordering and signs agree with Front.edge. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c : ℕ} {B A : Grid F}

section
variable {x : I → X} {rows cols : I → ℕ} {A₀ : I → Grid F}
  {T₀ : I → ℝ} {z : X → Board F} {g : X → Grid F}

def signed (m : ℕ) (B : Grid F) : Grid F := fun i j =>
  if decide (i < m) then B i j else if decide (j < m) then 0 - B j i else 0

theorem Cells.signed_read {m : X → ℕ} (v : Cells x (fun i => m (x i)) cols A₀ T)
    (h : Fixed F m) : Cells x cols cols (fun k => signed (m (x k)) (A₀ k)) T := by
  let J := Address cols cols
  let f := fun j : J => (x j.1,j.2.1.val,j.2.2.val)
  have a : Budget (fun j : J => T j.1) := fun j => v.budget j.1
  have t := Fixed.var (F:=F) (X:=X × ℕ × ℕ)
  have u := t.fst.seq h
  let top := fun j : J => decide (j.2.1.val < m (x j.1))
  let other := fun j : J => decide (j.2.2.val < m (x j.1))
  refine ⟨v.budget,?_⟩
  unfold signed
  apply Paid.choose a ((t.snd.fst.lt u).paid f a)
  · exact v.lookup.pull (fun j : {j : J // top j = true} =>
      ⟨j.val.1,⟨j.val.2.1.val,of_decide_eq_true j.2⟩,j.val.2.2⟩)
  · let G := {j : J // top j = false}
    have b : Budget (fun j : G => T j.val.1) := fun j => a j.1
    apply Paid.choose b ((t.snd.snd.lt u).paid (fun j : G => f j.1) b)
    · let D := {j : G // other j.1 = true}
      have e : Budget (fun j : D => T j.val.val.1) := fun j => b j.1
      have p := (t.fst.pair (t.snd.snd.pair t.snd.fst)).paid (fun j : D => f j.val.val) e
      have w := v.lookup.pull (fun j : D => ⟨j.val.val.1,
        ⟨j.val.val.2.2.val,of_decide_eq_true j.2⟩,j.val.val.2.1⟩)
      exact (p.seq w).thenFixed ((Fixed.lit 0).sub Fixed.var) e
    · exact (Fixed.lit 0).paid _ (fun j => b j.1)

end

/-! At a stop the board still contains its online pending lists. Left and right directions describe the current outward basis over that board. Price and owner arrays belong to the frozen input of the scan. -/
section

abbrev Frame (F : Type) := (ℕ × ℕ) × Board F × Basis F × Basis F
abbrev Stop (F : Type) := Frame F × Offset F × Mem ℕ × Mem ℤ
abbrev Ask (F : Type) := Stop F × (ℕ × ℕ) × Ray F × Ray F
abbrev Answers (F : Type) := F × F × F × F × F

def now (z : Frame F) := signed z.1.1 (express (read z.2.1) z.2.2.1 z.2.2.2)
def old (x : Stop F) := previous (now x.1) x.2.1 x.2.1
def current (x : Stop F) := gate (now x.1) x.2.2.1 x.2.2.1 x.2.2.2 x.2.2.2

def report (a : Ask F) : Answers F :=
  let x := a.1
  let q := x.2.2.2
  let i := a.2.1.1
  let j := a.2.1.2
  let v := a.2.2.1
  let w := a.2.2.2
  (now x.1 i j,old x i j,challenge q q (now x.1) x.2.1 v j,
   probe (current x) v w,probe (now x.1) v w)

structure Stored (z : Frame F) (w : ℕ) : Prop where
  good : Valid z.1.1 z.1.2 z.2.1
  short : Short z.1.1 z.1.2 w z.2.1
  left : Fits z.1.1 z.2.2.1
  right : Fits z.1.2 z.2.2.2

structure Safe (a : Ask F) (w : ℕ) : Prop where
  frame : Stored a.1.1 w
  stop : FixedSources a.1.1.1.2 a.1.2.1
  row : a.2.1.1 < a.1.1.1.2
  col : a.2.1.2 < a.1.1.1.2
  first : In a.1.1.1.2 a.2.2.1
  second : In a.1.1.1.2 a.2.2.2

variable {a : Ask F} {x : Stop F}

end

/-! The caller passes only one rectangular board, two bases, the stop arrays and the addresses. The old table is universally quantified outside the executable input. -/
theorem frame_cells {f : X → Frame F} {x : I → X} {cap : I → ℕ}
    (p : Fixed F f) (v : ∀ i, Stored (f (x i)) (cap i))
    (h : Budget T) (w : ∀ i, (cap i:ℝ) ≤ T i) :
    Cells x (fun i => (f (x i)).1.2) (fun i => (f (x i)).1.2)
      (fun i => now (f (x i))) T := by
  have t := Cells.board p.snd.fst x (fun i => (f (x i)).1.1) (fun i => (f (x i)).1.2) cap
    (fun i => (v i).good) (fun i => (v i).short) h w
  exact (t.transform p.snd.snd.fst p.snd.snd.snd
    (fun i => (v i).left) (fun i => (v i).right)).signed_read p.fst.fst

theorem report_paid (a : I → Ask F) (cap : I → ℕ) (v : ∀ i, Safe (a i) (cap i))
    (h : Budget T) (w : ∀ i, (cap i:ℝ) ≤ T i) :
    Paid F a (fun i => report (a i)) T := by
  have u := Fixed.var (F:=F) (X:=Ask F)
  have x := u.fst
  have t := frame_cells (x:=a) (cap:=cap) x.fst (fun i => (v i).frame) h w
  have r := t.previous_paid x.snd.fst x.snd.fst (fun i => (v i).stop) (fun i => (v i).stop)
  have g := t.gated x.snd.snd.fst x.snd.snd.fst x.snd.snd.snd x.snd.snd.snd
  have p := t.get u.snd.fst.fst u.snd.fst.snd (fun i => (v i).row) (fun i => (v i).col)
  have q := r.get u.snd.fst.fst u.snd.fst.snd (fun i => (v i).row) (fun i => (v i).col)
  have c := t.challenge_paid u.snd.snd.fst u.snd.fst.snd x.snd.snd.snd x.snd.snd.snd
    x.snd.fst (fun i => (v i).first) (fun i => (v i).col) (fun i => (v i).stop)
  have e := g.probe_paid u.snd.snd.fst u.snd.snd.snd (fun i => (v i).first) (fun i => (v i).second)
  have l := t.probe_paid u.snd.snd.fst u.snd.snd.snd (fun i => (v i).first) (fun i => (v i).second)
  exact p.pair (q.pair (c.pair (e.pair l)))

end NR53.Held
