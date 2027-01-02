import NR15.Run.Guard

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


variable {q : Row (X × ℕ) Bool} {g : Row (X × ℕ) X} {y z : X}

/-- A demand for one batch opens at most one recursive call. The
integer index is the layer number. Descent does not copy an array. -/
inductive Dive (q : Row (X × ℕ) Bool) (g : Row (X × ℕ) X) : ℕ → X → X → ℝ → Prop
  | zero (x : X) : Dive q g 0 x x 1
  | hold {x y : X} {k : ℕ} {t : ℝ} : 1 ≤ t → q (x,k) false t → g (x,k) y t → Dive q g (k+1) x y t
  | take {x w y : X} {k : ℕ} {t u : ℝ} : 1 ≤ t → q (x,k) true t → Dive q g k x w u →
      g (w,k) y t → Dive q g (k+1) x y (t+u)

theorem Dive.one (h : Dive q g k x y t) : 1 ≤ t := by
  induction h with
  | zero => exact le_rfl
  | hold e => exact e
  | take e _ _ _ ih => linarith

def diveCode (u : Code F (X × ℕ) Bool) (p : Code F (X × ℕ) X) : Code F (X × ℕ) X :=
  .divide .id (.pair (.branch u (.num 1) (.num 0)) .fst) .snd .snd
    (.seq (.pair .snd (.seq .fst .snd)) p)

theorem dive_zero (u : Code F (X × ℕ) Bool) (p : Code F (X × ℕ) X) (x : X) :
    (diveCode u p).run (x,0) = (x,1) := by simp [diveCode,Code.run,descend]

theorem dive_step (u : Code F (X × ℕ) Bool) (p : Code F (X × ℕ) X) (x : X) (k : ℕ) :
    (diveCode u p).run (x,k+1) =
    if (u.run (x,k)).1 then
      let v := (diveCode u p).run (x,k)
      let h := p.run (v.1,k)
      (h.1,(u.run (x,k)).2 + v.2 + h.2 + 7)
    else
      let h := p.run (x,k)
      (h.1,(u.run (x,k)).2 + h.2 + 5) := by
  cases t : (u.run (x,k)).1
  · simp [diveCode,Code.run,descend,t,iterations]
    omega
  · simp only [diveCode,Code.run]
    rw [descend]
    simp only [t,↓reduceIte,iterations]
    congr 1
    omega

theorem Bill.dive (l : Bill F q) (r : Bill F g) :
    Bill F (fun (x : X × ℕ) y t => Dive q g x.2 x.1 y t) := by
  obtain ⟨u,A,h⟩ := l
  obtain ⟨p,B,v⟩ := r
  let K := A+B+7
  refine ⟨diveCode u p,K,?_⟩
  rintro ⟨x,k⟩ y t (a : Dive q g k x y t)
  change ((diveCode u p).run (x,k)).1 = y ∧ (((diveCode u p).run (x,k)).2:ℝ) ≤ K*t
  induction a with
  | zero =>
    rw [dive_zero]
    simp [K]; linarith [Nat.cast_nonneg (α:=ℝ) A,Nat.cast_nonneg (α:=ℝ) B]
  | hold e i j =>
    rw [dive_step,(h i).1,ite_eq_right (by decide)]
    refine ⟨(v j).1,?_⟩
    dsimp [K]
    push_cast
    nlinarith only [e,(h i).2,(v j).2]
  | take e i _ j ih =>
    rw [dive_step,(h i).1,ite_eq_left rfl]
    dsimp only
    rw [ih.1]
    refine ⟨(v j).1,?_⟩
    unfold K at *
    push_cast at *
    linarith only [e,(h i).2,(v j).2,ih.2]


end NR15.Run
