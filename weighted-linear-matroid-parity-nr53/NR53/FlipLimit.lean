import NR53.FlipFixed
import NR53.RatioSelected
import NR53.RatioChoice

/-! The same list lookups and inverse used to solve the linear system are the ones paid for in the small wide product. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Flip
open Finset Matrix Module Skew Wedge Wedge.Spin Elim
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {A C : Matrix (Fin n) (Fin n) F} {side : Fin n → Bool} {X : List (Fin n)}
  {i j : Fin n}

section
variable {I : Type*} {T : I → ℝ} {s : ℝ}
variable (y : I → Packet F) (b : Budget T)
  (h : ∀ i, 0 < (y i).2.1.1) (l : ∀ i, height (y i) ≤ (y i).1.1.1)
  (u : ∀ i, (height (y i):ℝ) * (y i).1.1.1 ≤ T i)

section

include b h l u

theorem paid_answer (P : ProductSpec F s (fun m d => d ≤ m)) (hs : 2 < s)
    (a : ∀ i, WideChoice.tariff s (y i).2.1.1 (y i).1.1.1 ≤ T i) :
    Paid F y (fun i => answer (y i)) T := by
  let d := fun i => (y i).2.1.1
  let n := fun i => (y i).1.1.1
  have fm (i) : d i ≤ height (y i) := le_max_left _ _
  have dn (i) : d i ≤ n i := (fm i).trans (l i)
  have mp := fun i => (h i).trans_le (fm i)
  have np := fun i => (h i).trans_le (dn i)
  have z := Fixed.var (F:=F) (X:=Packet F)
  have v := Fixed.var (F:=F) (X:=(Packet F × ℕ) × ℕ)
  have w := v.fst.fst
  have r := w.snd.fst.snd.get v.fst.snd
  have c := w.snd.fst.snd.get v.snd
  have k := z.snd.fst.fst
  have p := Paid.input (F:=F) (a:=y) (T:=T)
  have t := p.snd.fst.fst
  have minor : Paid F y (fun i => pivotMinor (y i)) T :=
    Fixed.payRect k k (fixed_cell w.fst.fst r c) y b
      (fun i => box_le (mp i) (np i) (fm i) (dn i) (u i))
  have inv := (t.pair minor).seq ((paid_invert P hs d _ h).mono
    (fun i => (WideChoice.power (h i) (dn i) hs.le).trans (a i)))
  have entry := (w.fst.snd.get v.snd).branch
    (Fixed.by_test (r.eq v.snd) (.lit 1) (.lit 0)) (fixed_cell w.fst.fst r v.snd)
  have right : Paid F y (fun i => rhs (y i)) T :=
    Fixed.payRect k z.fst.fst.fst entry y b
      (fun i => box_le (mp i) (np i) (fm i) le_rfl (u i))
  let x := fun i => ((d i,d i),(invert (d i) (pivotMinor (y i))).2,rhs (y i))
  have arg : Paid F y (fun i => (x i,n i)) T :=
    ((t.pair t).pair (inv.snd.pair right)).pair p.fst.fst.fst
  exact arg.seq ((WideChoice.multiply P hs.le x n h dn (fun _ => le_rfl)).mono a)

end

/-! Both dense and thin multiplication estimates can be applied to exactly these second factors. -/
section

include b h l u

def job (y : Packet F) : Job F :=
  ((height y,y.2.1.1),left y,answer y)

theorem paid_execute (a : Paid F y (fun i => answer (y i)) T)
    (r : Paid F (fun i => (job (y i),(y i).1.1.1)) (fun i => prod (y i)) T) :
    Paid F y (fun i => execute (y i)) T := by
  have fm (i) : (y i).2.1.1 ≤ height (y i) := le_max_left _ _
  have rm (i) : (y i).2.2.2.1 ≤ height (y i) := le_max_right _ _
  have mp := fun i => (h i).trans_le (fm i)
  have np := fun i => (mp i).trans_le (l i)
  have z := Fixed.var (F:=F) (X:=Packet F)
  have v := Fixed.var (F:=F) (X:=(Packet F × ℕ) × ℕ)
  have w := v.fst.fst
  have k := w.snd.snd.snd.snd.get v.fst.snd
  have c := w.snd.fst.snd.get v.snd
  have t := (w.fst.snd.get k).branch
    (Fixed.by_test (k.eq c) ((Fixed.lit 0).sub (.lit 1)) (.lit 0)) (fixed_cell w.fst.fst k c)
  have d : Paid F y (fun i => left (y i)) T :=
    Fixed.payRect fixed_height z.snd.fst.fst t y b
      (fun i => box_le (mp i) (np i) le_rfl ((fm i).trans (l i)) (u i))
  have p := Paid.input (F:=F) (a:=y) (T:=T)
  have e := ((((fixed_height.paid y b).pair p.snd.fst.fst).pair
    (d.pair a)).pair p.fst.fst.fst).seq r
  have x := Fixed.var (F:=F) (X:=Packet F × Grid F)
  have g := Fixed.var (F:=F) (X:=((Packet F × Grid F) × ℕ) × ℕ)
  have s := g.fst.fst.fst
  have k := s.snd.snd.snd.snd.get g.fst.snd
  have q := ((s.fst.snd.get k).either (s.fst.snd.get g.snd)).branch (.lit 0)
    (fixed_cell s.fst.fst k g.snd)
  have o := q.sub ((g.fst.fst.snd.get g.fst.snd).get g.snd)
  have box := fun i => box_le (mp i) (np i) (rm i) le_rfl (u i)
  have final : Paid F y (fun i => out (y i)) T :=
    (p.pair e).seq (Fixed.payRect x.fst.snd.snd.snd.fst x.fst.fst.fst.fst o _ b box)
  exact p.fst.fst.fst.pair (p.snd.snd.fst.pair
    ((p.snd.snd.snd.pair final).seq (paid_write _ b (fun i => (box i).1))))

end

end

/-! The empty set is recognized after scanning the mask. Each nonempty pivot admits both the general rectangular bound and an estimate depending on the number of changes. -/
section
universe u
variable {I : Type u} {T : I → ℝ} {s : ℝ}
variable (x : I → Request F) (b : Budget T)
  (l : ∀ i, height (build (x i)) ≤ (x i).1.1)
  (t : ∀ i, ((x i).1.1:ℝ) ≤ T i)

include b l t

omit l in
theorem paid_if
    (p : ∀ (J : Type u) (f : J → I), (∀ j, 0 < (build (x (f j))).2.1.1) →
      Paid F (fun j => build (x (f j))) (fun j => execute (build (x (f j)))) (fun j => T (f j))) :
    Paid F x (fun i => run (x i)) T := by
  let y := fun i => build (x i)
  apply (paid_build x b t).seq
  have z := Fixed.var (F:=F) (X:=Packet F)
  apply Paid.test (p:=fun i => (y i).2.1.1=0) b ((z.snd.fst.fst.eq (.num 0)).paid y b)
  · exact (Paid.input (F:=F)).fst.fst.congr (fun i => (ite_eq_left i.property).symm)
  · exact (p _ Subtype.val (fun i => Nat.pos_of_ne_zero i.property)).congr
      (fun i => (ite_eq_right i.property).symm)

theorem paid (P : ProductSpec F s (fun m d => d ≤ m)) (hs : 2 < s)
    (r : ∀ i, WideChoice.tariff s (height (build (x i))) (x i).1.1 ≤ T i) :
    Paid F x (fun i => run (x i)) T := by
  apply paid_if x b t
  intro J f d
  let y := fun j => build (x (f j))
  let n := fun j => (x (f j)).1.1
  have g (j) : (y j).2.1.1 ≤ height (y j) := le_max_left _ _
  have m (j) : 0 < height (y j) := (d j).trans_le (g j)
  have u (j) : (height (y j):ℝ) * n j ≤ T (f j) := (WideChoice.cover (m j) hs.le).trans (r (f j))
  have w := paid_answer y (fun j => b (f j)) d (fun j => l (f j)) u P hs
    (fun j => (WideChoice.increase hs.le (g j) le_rfl).trans (r (f j)))
  exact paid_execute y (fun j => b (f j)) d (fun j => l (f j)) u w
    ((WideChoice.multiply P hs.le (fun j => job (y j)) n m (fun j => l (f j)) g).mono (fun j => r (f j)))

theorem paid_thin (P : ProductSpec F (s+1/4) (fun m d => d ≤ m))
    (Q : ProductSpec F s Thin) (hs : 2 ≤ s)
    (r : ∀ i, narrowTime s (height (build (x i))) (build (x i)).2.1.1 (x i).1.1 ≤ T i) :
    Paid F x (fun i => run (x i)) T := by
  apply paid_if x b t
  intro J f d
  let y := fun j => build (x (f j))
  let n := fun j => (x (f j)).1.1
  have g (j) : (y j).2.1.1 ≤ height (y j) := le_max_left _ _
  have m (j) : 0 < height (y j) := (d j).trans_le (g j)
  have u (j) : (height (y j):ℝ) * n j ≤ T (f j) := (narrow_cover (m j) hs).trans (r (f j))
  have w := paid_answer y (fun j => b (f j)) d (fun j => l (f j)) u P (by linarith)
    (fun j => (WideChoice.use_plain _ _ _).trans ((wide_le_narrow (d j) (g j) hs).trans (r (f j))))
  exact paid_execute y (fun j => b (f j)) d (fun j => l (f j)) u w
    ((Q.narrow hs (fun j => job (y j)) n m (fun j => l (f j))).mono (fun j => r (f j)))

end

/-! A convenient uniform upper bound handles empty boards and includes scanning the input and allocating all temporary arrays. -/
section
variable {I : Type*} {T : I → ℝ} {s : ℝ}

def budget (s : ℝ) (m n : ℕ) := WideChoice.tariff s (2*m+1) (n+1)

theorem upper (hs : 2 ≤ s) (m n : ℕ) : (n:ℝ)+1 ≤ budget s m n := by
  have e := WideChoice.cover (t:=n+1) (Nat.succ_pos (2*m)) hs
  rw [Nat.cast_add_one n] at e
  have l : (1:ℝ) ≤ ((2*m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos (2*m)
  exact (le_mul_of_one_le_left (by positivity) l).trans e

theorem fits (hs : 2 ≤ s) {m d : ℕ} (h : d ≤ 2*m) (n : ℕ) :
    WideChoice.tariff s d n ≤ budget s m n := by
  exact WideChoice.increase hs (h.trans (Nat.le_succ _)) (Nat.le_succ _)

theorem uniform (x : I → Request F) (P : ProductSpec F s (fun m d => d ≤ m))
    (hs : 2 < s) (m : I → ℕ) (l : ∀ i, height (build (x i)) ≤ (x i).1.1)
    (w : ∀ i, height (build (x i)) ≤ 2*m i) :
    Paid F x (fun i => run (x i)) (fun i => budget s (m i) (x i).1.1) := by
  apply paid x _ l _ P hs (fun i => fits hs.le (w i) _)
  · intro i;exact (le_add_of_nonneg_left (by positivity)).trans (upper hs.le _ _)
  · intro i;exact (le_add_of_nonneg_right (by positivity)).trans (upper hs.le _ _)

end

end NR53.Flip
