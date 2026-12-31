import NR53.Budget

/-!
A two-child divide-and-conquer rule. The second problem is constructed
after receiving the actual result of the first one. Its cost is paid
before the second recursive call. The recurrence is closed by a uniform
strict ratio between the children's budgets and the parent's budget.
-/
set_option autoImplicit false
namespace NR53

structure Fork (I : Type*) (X Y : Type) where
  depth : I → ℕ
  arg : I → X
  val : I → Y
  bill : I → ℝ
  left : I → I
  right : I → I

namespace Fork
variable {I : Type*} {X Y F : Type} [Field F] [DecidableEq F]

abbrev Node (A : Fork I X Y) := {i // 0 < A.depth i}
abbrev Tip (A : Fork I X Y) := {i // A.depth i = 0}

def descendCode (z : Code F X Y) (base : Code F X Y) (p : Code F X X)
    (q : Code F (X × Y) X) (m : Code F ((X × Y) × Y) Y) :
    Code F (X × ℕ) Y :=
  let test : Code F (((X × ℕ) × ℕ) × Y) Bool :=
    .seq (.pair (.seq .fst .snd) (.num 0)) .eq
  let a : Code F (((X × ℕ) × ℕ) × Y) X :=
    .seq .fst (.seq .fst .fst)
  let arg := a.pair .snd
  .divide base (.pair (.num 2) (.seq .fst z))
    (.branch test (.seq a p) (.seq arg q))
    (.branch (.seq .fst test) .snd (.seq (.pair (.seq .fst arg) .snd) m))
    .snd

theorem step (z : Code F X Y) (base : Code F X Y) (p : Code F X X)
    (q : Code F (X × Y) X) (m : Code F ((X × Y) × Y) Y) (x : X) (d : ℕ) :
    let c := descendCode z base p q m
    let a := p.run x
    let l := c.run (a.1,d)
    let b := q.run (x,l.1)
    let r := c.run (b.1,d)
    let y := m.run ((x,l.1),r.1)
    c.run (x,d+1) =
      (y.1,20+(z.run x).2+a.2+l.2+b.2+r.2+y.2) := by
  simp only [descendCode,Code.run]
  rw [descend]
  simp only [iterations,decide_true,ite_true,Nat.one_ne_zero,decide_false,
    Bool.false_eq_true,ite_false]
  congr 1
  omega

theorem base_eq (z : Code F X Y) (base : Code F X Y) (p : Code F X X)
    (q : Code F (X × Y) X) (m : Code F ((X × Y) × Y) Y) (x : X) :
    (descendCode z base p q m).run (x,0) = ((base.run x).1,(base.run x).2+1) := by
  simp only [descendCode,Code.run,descend]

theorem charge (A : Fork I X Y) {θ : ℝ} (hθ : θ < 1)
    (budget : Budget A.bill) (work : I → ℝ) (hw : Budget work) {dummy : Y} (z : Fixed F (fun _ : X => dummy))
    (down : ∀ i, 0 < A.depth i →
      A.depth (A.left i)+1 = A.depth i ∧ A.depth (A.right i)+1 = A.depth i)
    (sum : ∀ i, 0 < A.depth i →
      A.bill (A.left i) + A.bill (A.right i) + (1-θ)*work i ≤ A.bill i)
    (leaf : Paid F (fun i : A.Tip => A.arg i) (fun i => A.val i) (fun i => A.bill i))
    (first : Paid F (fun i : A.Node => A.arg i) (fun i => A.arg (A.left i))
      (fun i => work i))
    (second : Paid F (fun i : A.Node => (A.arg i,A.val (A.left i)))
      (fun i => A.arg (A.right i)) (fun i => work i))
    (merge : Paid F (fun i : A.Node => ((A.arg i,A.val (A.left i)),A.val (A.right i)))
      (fun i => A.val i) (fun i => work i)) :
    Paid F (fun i => (A.arg i,A.depth i)) A.val A.bill := by
  obtain ⟨K,z,hz⟩ := z
  obtain ⟨b,B,hb⟩ := leaf
  obtain ⟨p,P,hp⟩ := first
  obtain ⟨q,Q,hq⟩ := second
  obtain ⟨m,M,hm⟩ := merge
  let D := (20:ℝ)+K+P+Q+M
  obtain ⟨C,hC⟩ := exists_nat_gt (max ((B:ℝ)+1) (D/(1-θ)))
  have bc : (B:ℝ)+1 ≤ C := (le_max_left _ _).trans hC.le
  have dc : D ≤ C*(1-θ) :=
    (div_le_iff₀ (by linarith : 0 < 1-θ)).mp ((le_max_right _ _).trans hC.le)
  let c := descendCode z b p q m
  refine ⟨c,C,?_⟩
  intro i
  dsimp only
  generalize he : A.depth i = d
  induction d generalizing i with
  | zero =>
    have hu := hb ⟨i,he⟩
    simp only [c,base_eq,Nat.cast_add,Nat.cast_one]
    refine ⟨hu.1,?_⟩
    calc
      _ ≤ B*A.bill i + A.bill i := add_le_add hu.2 (budget i)
      _ = (B+1:ℝ)*A.bill i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right bc (budget.nonneg i)
  | succ d ih =>
    have hi : 0 < A.depth i := by omega
    obtain ⟨dl,dr⟩ := down i hi
    obtain ⟨el,tl⟩ := ih (A.left i) (by omega)
    obtain ⟨er,tr⟩ := ih (A.right i) (by omega)
    have ep : (p.run (A.arg i)).1 = A.arg (A.left i) := (hp ⟨i,hi⟩).1
    have eq : (q.run (A.arg i,A.val (A.left i))).1 = A.arg (A.right i) :=
      (hq ⟨i,hi⟩).1
    have e := step z b p q m (A.arg i) d
    change (c.run _).1 = _ ∧ ((c.run _).2 : ℝ) ≤ _
    dsimp only at e
    rw [show descendCode z b p q m = c from rfl] at e
    rw [e,ep,el,eq,er]
    refine ⟨(hm ⟨i,hi⟩).1,?_⟩
    simp only [Nat.cast_add,Nat.cast_ofNat]
    have tk : ((z.run (A.arg i)).2:ℝ) ≤ K*work i :=
      (Nat.cast_le.mpr (hz _).2).trans (le_mul_of_one_le_right (by positivity) (hw i))
    have u1 := mul_le_mul_of_nonneg_left (sum i hi) (Nat.cast_nonneg (α := ℝ) C)
    have u2 := mul_le_mul_of_nonneg_right dc (hw.nonneg i)
    dsimp only [D] at u2
    have tp := (hp ⟨i,hi⟩).2
    have tq := (hq ⟨i,hi⟩).2
    have tm := (hm ⟨i,hi⟩).2
    dsimp only at tp tq tm
    linarith only [tk,tl,tr,tp,tq,tm,u1,u2,hw i]

theorem implement (A : Fork I X Y) {θ : ℝ} (hθ : θ < 1)
    (budget : Budget A.bill) {dummy : Y} (z : Fixed F (fun _ : X => dummy))
    (down : ∀ i, 0 < A.depth i →
      A.depth (A.left i)+1 = A.depth i ∧ A.depth (A.right i)+1 = A.depth i)
    (sum : ∀ i, 0 < A.depth i →
      A.bill (A.left i) + A.bill (A.right i) ≤ θ * A.bill i)
    (leaf : Paid F (fun i : A.Tip => A.arg i) (fun i => A.val i) (fun i => A.bill i))
    (first : Paid F (fun i : A.Node => A.arg i) (fun i => A.arg (A.left i))
      (fun i => A.bill i))
    (second : Paid F (fun i : A.Node => (A.arg i,A.val (A.left i)))
      (fun i => A.arg (A.right i)) (fun i => A.bill i))
    (merge : Paid F (fun i : A.Node => ((A.arg i,A.val (A.left i)),A.val (A.right i)))
      (fun i => A.val i) (fun i => A.bill i)) :
    Paid F (fun i => (A.arg i,A.depth i)) A.val A.bill := by
  refine A.charge hθ budget A.bill budget z down ?_ leaf first second merge
  intro i hi
  linarith only [sum i hi]

end Fork
end NR53
