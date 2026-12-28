import GMP.Panels.Cell

/-!
# Testing one possible realized exit with four scalar contacts
-/

namespace GMP.Panels.Commit

open GMP.Cost UMP.Root

variable {S R : Type} {n : ℕ} (E : Entry S)

/-- Rectangle, varying-side flag, fixed partner, opposite pair. -/
abbrev Face (X : Type) := ℕ × Bool × X × X × X

def Face.recode {X Y : Type} (f : X → Y) (w : Face X) : Face Y :=
  (w.1,w.2.1,f w.2.2.1,f w.2.2.2.1,f w.2.2.2.2)

def Face.value (A : Table R R) (w : Face R) (x : R) : Bit :=
  let c := strand A w.2.1
  let y := w.2.2.1
  let a := w.2.2.2.1
  let b := w.2.2.2.2
  c x a * c y b - c x b * c y a

/-- The varying side can be an original coordinate, a virtual
basis vector, or a cofactor. The partner is kept fixed. -/
def Face.trial (A : Table R R) (w : Face R) (f : R → Bit) : Bit :=
  let c := strand A w.2.1
  let y := w.2.2.1
  let a := w.2.2.2.1
  let b := w.2.2.2.2
  f a * c y b - f b * c y a

def test (x : Bit × Bit × Bit × Bit) : Run Bool :=
  Cost.bind (fmul x.1 x.2.2.2) fun a =>
  Cost.bind (fmul x.2.1 x.2.2.1) fun b =>
  Cost.bind (fsub a b) fun c =>
  Cost.bind (isZero c) neg

theorem test_expr : Expr Bit test := by certify_cost

theorem same_decision (p : Prop) (a b : Decidable p) : @decide p a = @decide p b := by
  rw [Subsingleton.elim a b]

theorem test_eq (a b c d : Bit) : test (a,b,c,d) = (decide (a*d-b*c ≠ 0),9) := by
  simp [test,Cost.bind,fmul,fsub,isZero,neg]
  apply same_decision

abbrev Query := Face Spot × Spot

def square (z : S × Query) : Run (S × Bool) :=
  let w := z.2.1
  let x := z.2.2
  Cost.bind (frame E.plain.run (z.2,z.1,w.1,w.2.1,x,w.2.2.2.1)) fun a =>
  let w := a.1.1
  Cost.bind (frame E.plain.run ((w,a.2.2),a.2.1,w.1,w.2.1,a.1.2,w.2.2.2.2)) fun b =>
  let w := b.1.1
  Cost.bind (frame (probe E) ((b.1,b.2.2),b.2.1,w.1,w.2.1,w.2.2.1,w.2.2.2.1)) fun c =>
  let w := c.1.1.1
  Cost.bind (frame (probe E)
    ((c.1.1.2,c.1.2,c.2.2),c.2.1,w.1,w.2.1,w.2.2.1,w.2.2.2.2)) fun d =>
  Cost.bind (test (d.1.1,d.1.2.1,d.1.2.2,d.2.2)) fun hit =>
  ret (d.2.1,hit)

theorem square_checked : Checked Bit (square E) := by
  certify_cost [Checked.frame (W := Query) E.plain.checked,
    Checked.frame (W := Face Spot × Bit) E.plain.checked,
    Checked.frame (W := (Face Spot × Bit) × Bit) (probe_checked E),
    Checked.frame (W := Bit × Bit × Bit) (probe_checked E),test_expr]

theorem square_eq (s : S) (d : ℕ) (row : Bool) (x y a b : Spot) :
    let t := E.plain.run (s,d,row,x,a)
    let u := E.plain.run (t.1.1,d,row,x,b)
    let v := probe E (u.1.1,d,row,y,a)
    let w := probe E (v.1.1,d,row,y,b)
    let r := test (t.1.2,u.1.2,v.1.2,w.1.2)
    square E (s,(d,row,y,a,b),x) =
      ((w.1.1,r.1),t.2+(u.2+(v.2+(w.2+(r.2+0+1)+1)+1)+1)+1) := by
  rfl

structure Supported (F : Funds S) (N : Names n R) (B : Board R) (w : Face (Index n))
    (x : Index n) (T : R → Bit) : Prop where
  first : TrialTouch E F w.1 w.2.1 x w.2.2.2.1 (T (N.atFlag w.2.2.2.1))
  second : TrialTouch E F w.1 w.2.1 x w.2.2.2.2 (T (N.atFlag w.2.2.2.2))
  third : Touch E F N B w.1 w.2.1 w.2.2.1 w.2.2.2.1
  fourth : Touch E F N B w.1 w.2.1 w.2.2.1 w.2.2.2.2

variable {E} {F : Funds S} {N : Names n R} {B : Board R} {w : Face (Index n)}
  {x : Index n} {s : S} {T : R → Bit}

theorem Supported.square (h : Supported E F N B w x T) (ok : F.valid s) :
    let z := Commit.square E (s,Face.recode address w,address x)
    Pays F s z (4*F.price+22) ∧ z.1.2 =
      decide (Face.trial B.A (Face.recode N.atFlag w) T ≠ 0) := by
  obtain ⟨p₁,v₁⟩ := h.first _ ok
  obtain ⟨p₂,v₂⟩ := h.second _ p₁.valid
  obtain ⟨p₃,v₃⟩ := h.third.run p₂.valid
  obtain ⟨p₄,v₄⟩ := h.fourth.run p₃.valid
  dsimp only [Face.recode]
  rw [square_eq,test_eq]
  refine ⟨?_,?_⟩
  · apply (p₁.combine (p₂.combine (p₃.combine p₄))).pad
    dsimp only
    omega
  · dsimp only [Face.trial]
    rw [v₄,v₃,v₂,v₁]
    apply same_decision

end GMP.Panels.Commit
