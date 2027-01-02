import NR53.GuardPaid

/-! A single recursive descent with early termination and a return
action. The depth bound does not charge unused stack frames. -/
set_option autoImplicit false
namespace NR53.StackFold
variable {F X Y : Type} [Field F] [DecidableEq F]
  (b : X → Y) (p : X → Bool) (go : X → X) (add : X × Y → Y)

def run : ℕ → X → Y
  | 0, x => b x
  | n+1, x => if p x then add (x,run n (go x)) else b x

def steps : ℕ → X → ℕ
  | 0, _ => 0
  | n+1, x => if p x then steps n (go x) + 1 else 0

variable (l : Code F X Y) (q : Code F X Bool) (g : Code F X X) (j : Code F (X × Y) Y)

def code : Code F (X × ℕ) Y :=
  .divide l
    (.pair (.seq .fst (.branch q (.num 1) (.num 0))) (.seq .fst l))
    (.seq (.seq .fst (.seq .fst .fst)) g)
    (.seq (.pair (.seq .fst (.seq .fst (.seq .fst .fst))) .snd) j)
    .snd

variable (x : X) (n : ℕ)
theorem zero : (code l q g j).run (x,0) = ((l.run x).1,(l.run x).2+1) := rfl

theorem stop (h : (q.run x).1 = false) :
    (code l q g j).run (x,n+1) = ((l.run x).1,(q.run x).2+(l.run x).2+5) := by
  simp [code,Code.run,descend,h,iterations]
  omega

theorem more (h : (q.run x).1 = true) :
    (code l q g j).run (x,n+1) =
      let y := (code l q g j).run ((g.run x).1,n)
      let t := j.run (x,y.1)
      (t.1,(q.run x).2+(l.run x).2+(g.run x).2+t.2+7+y.2) := by
  simp [code,Code.run,descend,h,iterations]
  omega

variable {b p go add} {U : X → ℝ}
theorem paid (hu : Budget U) (pres : ∀ x, U (go x) = U x)
    (leaf : Paid F id b U) (test : Paid F id p U)
    (act : Paid F id go U) (join : Paid F id add (fun x => U x.1)) :
    Paid F (fun x : X × ℕ => x) (fun x => run b p go add x.2 x.1)
      (fun x => ((steps p go x.2 x.1:ℝ)+1)*U x.1) := by
  obtain ⟨l,L,hl⟩ := leaf
  obtain ⟨q,Q,hq⟩ := test
  obtain ⟨g,G,hg⟩ := act
  obtain ⟨j,J,hj⟩ := join
  let C := L+Q+G+J+7
  refine ⟨code l q g j,C,?_⟩
  rintro ⟨x,n⟩
  simp only [id_eq] at hl hq hg hj ⊢
  induction n generalizing x with
  | zero =>
    rw [zero,run,steps]
    refine ⟨(hl x).1,?_⟩
    unfold C
    push_cast
    nlinarith [hu x,(hl x).2]
  | succ n ih =>
    cases h : p x with
    | false =>
      rw [stop _ _ _ _ _ _ ((hq x).1.trans h),run,steps,h]
      refine ⟨by simpa using (hl x).1,?_⟩
      simp only [Bool.false_eq_true,↓reduceIte]
      unfold C
      push_cast
      nlinarith [hu x,(hl x).2,(hq x).2]
    | true =>
      obtain ⟨u,v⟩ := ih (go x)
      rw [pres] at v
      rw [more _ _ _ _ _ _ ((hq x).1.trans h),run,steps,h]
      simp only [(hg x).1,u,↓reduceIte]
      refine ⟨(hj _).1,?_⟩
      let y := run b p go add n (go x)
      have w : ((j.run (x,y)).2:ℝ) ≤ J*U x := (hj (x,y)).2
      have t : (Q:ℝ)*U x + L*U x + G*U x + J*U x + 7 ≤ C*U x := by
        unfold C; push_cast; nlinarith [hu x]
      push_cast
      dsimp [y] at w
      linarith [(hl x).2,(hq x).2,(hg x).2]

end NR53.StackFold
