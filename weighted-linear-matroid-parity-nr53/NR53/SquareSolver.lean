import NR53.SquareBatch
import NR53.FifthDispatch
import NR53.FifthSolver

/-! A square-root schedule for all legal starting charts. Shortest exchanges of length one and three use the same width. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Ordinary.Route.SquareRoot
open Finset Len NR53.Ladder.Bands
variable {F : Type} [Field F] [DecidableEq F] {x : Input F} {a : State F}
  {d r b L j u q t : ℕ} {v : Answer} {y : Fragment} {z : Cursor} {p : Builder F}
  {δ : ℝ} {I : Type*} {T : I → ℝ}

def choose (p : Builder F) (a : State F) (g : Fifth.Reply) : Fragment :=
  if a.1.rows < g.1 then (0,0,a.2) else
    (g.1,if block a.1.rows g.1 < 2 then (1,g.2) else Fifth.series p a g.1 (block a.1.rows g.1))

theorem gives (p : Builder F) (v : Valid a) (l : 0 < a.1.rows)
    {g : Fifth.Reply} (t : Report a a.1.rows g) :
    Offers (Nat.sqrt a.1.rows) a.1 a.2 (choose p a g) := by
  unfold choose
  split
  · exact Or.inl ⟨rfl,rfl,t.complete v le_rfl ‹_›⟩
  next u =>
    obtain ⟨w,e⟩ := t.hit (le_of_not_gt u)
    split
    next q =>
      right
      have m := t.lower
      rw [← e] at m
      have z : size (Nat.sqrt a.1.rows) g.1 = 1 := by
        have : 0 < size (Nat.sqrt a.1.rows) g.1 := size_pos _ _
        unfold block at q;omega
      refine ⟨?_,Or.inl (show size (Nat.sqrt a.1.rows) g.1 ^ 2 ≤ 1 by rw [z];decide)⟩
      change Window _ _ _ _ _ g.1 1
      rw [← e];exact Window.single v w m
    next q =>
      have h := (w.length v).1
      have r := Fifth.any_series p v l t.lower ⟨_,_,w,e⟩
        (range_ok (by omega : 0 < g.1) (le_of_not_gt q))
      exact Or.inr ⟨r.1,r.2.2⟩

def service (p : Builder F) : Service F where
  capacity := Nat.sqrt
  pos := pos
  run a := choose p a ((HI.first F).run a)
  gives _ _ l v := gives p v l ((HI.first F).ok _ v l)

/-! Pay for the shortest search, the square root, the branch and the actual chosen batch in one program. -/
theorem paid_service (h : 0 < δ) (c : p.Fast δ) (a : I → State F)
    (v : ∀ i, Valid (a i)) (l : ∀ i, 0 < (a i).1.rows) :
    Paid F (fun i => entry (a i)) (fun i => (service p).run (a i))
      (fun i => (block (a i).1.rows ((service p).run (a i)).1:ℝ)*Fifth.W δ (a i).1) := by
  let r := fun i => (a i).1.rows
  let g := fun i => (HI.first F).run (a i)
  let y := fun i => choose p (a i) (g i)
  let T := fun i => (block (r i) (y i).1:ℝ)*Fifth.W δ (a i).1
  have u := unit_charged F h
  have w (i) : Fifth.W δ (a i).1 ≤ T i :=
    le_mul_of_one_le_left (zero_le_one.trans (u.one (l i))) (by exact_mod_cast size_pos (Nat.sqrt (r i)) (y i).1)
  have k : Budget T := fun i => (u.one (l i)).trans (w i)
  have x := Paid.input (F := F) (a := fun i => entry (a i)) (T := T)
  have R := x.fst.fst.fst.fst
  have b₀ := R.seq (paid_sqrt F r k (fun i => (u.rows (l i)).trans (w i)))
  have d := (HI.paid_first a v l).mono (fun i =>
    (show HI.runTime (a i).1 ≤ Fifth.W δ (a i).1 from
      le_add_of_nonneg_left (by unfold Greedy.rate wideTime;positivity)).trans (w i))
  have test := (R.pair d.fst).thenFixed (Fixed.left.lt Fixed.right) k
  change Paid F _ y T
  apply Paid.test (p := fun i => r i < (g i).1) k test
  · let D := {i // r i < (g i).1}
    have n := (Fixed.num (F := F) 0).paid (fun i => entry (a i)) k
    apply ((n.pair (n.pair x.fst.snd)).pull (fun i : D => i.val)).congr
    intro i;unfold y;rw [choose,ite_eq_left i.property];rfl
  · let D := {i // ¬ r i < (g i).1}
    let f := fun i : D => i.val
    let Z := fun i : D => T i
    have k₀ : Budget Z := fun i => k i
    have b := (b₀.pair d.fst).thenFixed (fixed_size Fixed.left Fixed.right) k
    have o := b.thenFixed (Fixed.var.lt (.num 2)) k
    apply Paid.test (p := fun i : D => block (r i) (g i).1 < 2) k₀ (o.pull f)
    · let E := {i : D // block (r i) (g i).1 < 2}
      have n := (Fixed.num (F := F) 1).paid (fun i => entry (a i)) k
      apply ((d.fst.pair (n.pair d.snd)).pull (fun i : E => (i.val).val)).congr
      intro i;unfold y;rw [choose,ite_eq_right i.val.property,ite_eq_left i.property]
    · let E := {i : D // ¬block (r i) (g i).1 < 2}
      have m (i : E) : Report (a i) (r i) (g i) := (HI.first F).ok _ (v i) (l i)
      have t (i : E) : Hit (a i) (g i).1 := by
        obtain ⟨j,e⟩ := (m i).hit (le_of_not_gt i.val.property)
        exact ⟨_,_,j,e⟩
      have w₀ (i : E) : (block (r i) (g i).1:ℝ)*Fifth.W δ (a i).1 ≤ T i := by
        unfold T y;rw [choose,ite_eq_right i.val.property]
      have q (i : E) : BatchFit (a i) (g i).1 (block (r i) (g i).1) := by
        obtain ⟨_,_,j,e⟩ := t i
        have := (j.length (v i)).1
        exact range_ok (by omega) (le_of_not_gt i.property)
      have z := Fifth.paid_common h c (fun i : E => a i) (fun i => (g i).1)
        (fun i => block (r i) (g i).1) (fun i => v i)
        (fun i => l i) (fun i => (m i).lower) t q
      let e := fun i : E => i.val.val
      have job := (((x.pair d.fst).pair b).pull e).seq (z.mono w₀)
      apply ((d.fst.pull e).pair job).congr
      intro i;unfold y;rw [choose,ite_eq_right i.val.property,ite_eq_right i.property]

theorem charged (h : 0 < δ) (c : p.Fast δ) :
    Charged (2+δ) (oneRate (2+δ)) (service p) := by
  have w := unit_charged F h
  exact ⟨w.square,w.thin,w.power,w.cover,paid_service h c Subtype.val
    (fun i : Entry F => i.property.1) (fun i => i.property.2)⟩

/-! Maximum cardinality in time proportional to the square root of the row count times the cost of one search, up to logarithmic factors. -/
theorem bill (hδ : 0 < δ) (c : p.Fast δ) (a : Valid (x,v)) (h : 0 < x.rows)
    (l : L ≤ x.rows) :
    billLoop (oneRate (2+δ)) (service p) x v L ≤ price x.rows*oneRate (2+δ) x := by
  have u := charged hδ c
  obtain ⟨q,t,y,k⟩ := u.pays a h L
  exact k.trans (mul_le_mul_of_nonneg_right (estimate h l y.tour.total) (zero_le_one.trans (u.one h)))

theorem paid_result (hδ : 0 < δ) (c : p.Fast δ)
    (x : I → Input F) (v : I → Answer) (L : I → ℕ)
    (a : ∀ i, Valid (x i,v i)) (h : ∀ i, 0 < (x i).rows)
    (l : ∀ i, L i ≤ (x i).rows) :
    Paid F (fun i => (entry (x i,v i),L i))
      (fun i => output (service p) (x i) (v i) (L i))
      (fun i => price (x i).rows * oneRate (2+δ) (x i)) :=
  ((charged hδ c).paid_loop x v L a h).mono (fun i => bill hδ c (a i) (h i) (l i))

def run (x : Input F) (v : Answer) (L : ℕ) :=
  output (service (Fifth.builder F)) x v L

theorem correct (a : Valid (x,v)) (h : 0 < x.rows) (L : ℕ) :
    Exit x v L (run x v L) :=
  finishes a h _ L

end NR53.Ordinary.Route.SquareRoot
