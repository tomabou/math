import NR15.Root.HighSurvey

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Range
open NR53.Forest NR53.Phase
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

theorem paid_prep (x : I → Page F) {n : I → ℕ} (q : Square n T)
    (a : ∀ i, (x i).1.rows < n i)
    (b : ∀ i, (x i).2.1+1 < n i) (y : ∀ i, (n i:ℝ)*n i*logFactor (x i).1.rows ≤ T i) :
    Paid F x (fun i => prep (x i)) T := by
  have g := Paid.input (F:=F) (a:=x) (T:=T)
  have v := g.fst.fst.fst.pair g.snd
  exact (g.fst.pair g.snd.snd.fst).pair (v.seq
    ((paid_tree q a b).fst.pair (Tree.paid_paths q a b y)))

theorem fixed_value {X : Type} {g : X → Data F} {a b : X → ℕ}
    (q : Fixed F g) (r : Fixed F a) (s : Fixed F b) :
    Fixed F (fun x => value (g x) (a x) (b x)) :=
  ((q.fst.snd.get r).plus (q.fst.snd.get s)).plus
    ((((q.snd.snd.get r).get (q.snd.fst.get s)).snd.asInt).plus
      (((q.snd.snd.get s).get (q.snd.fst.get r)).snd.asInt))

theorem paid_search (g : I → Data F) (a : I → Mem ℕ) (h : Budget T)
    (v : ∀ i, Legs.time (g i).1 ≤ T i) :
    Paid F (fun i => (g i,a i)) (fun i => search (g i) (a i)) T := by
  let X := Data F × Mem ℕ
  have p : Fixed F (fun x : X => x.1.1.1.pairs) := by circuit
  have r : Fixed F (fun x : X => x.1.1.1.rows) := by circuit
  have j : Fixed F (fun x : (X × ℕ) × ℕ => Legs.present x.1.1.1.1.1 x.1.2 x.2) := by circuit
  have w : Fixed F (fun x : (X × ℕ) × ℕ => value x.1.1.1 (x.1.1.2 x.1.2) x.2) := by
    let e := Fixed.var (F:=F) (X:=(X × ℕ) × ℕ)
    exact fixed_value e.fst.fst.fst (e.fst.fst.snd.get e.fst.snd) e.snd
  refine p.tableMax r j w (fun i => (g i,a i)) h ?_
  intro i
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (show ((g i).1.1.pairs:ℝ) ≤ 2*(g i).1.1.pairs+1
    by linarith [Nat.cast_nonneg (α:=ℝ) (g i).1.1.pairs]) (by positivity)).trans (v i)

theorem paid_ends (g : I → Data F) (h : Budget T) (v : ∀ i, Legs.time (g i).1 ≤ T i) :
    Paid F g (fun i => (left (g i),right (g i))) T := by
  have y := (Paid.input.pair ((Fixed.num 0).empty.paid g h)).seq
    (paid_search g (fun _ _ => 0) h v)
  exact y.pair ((Paid.input.pair y).seq (paid_search g (fun i => left (g i)) h v))

def cost (g : Data F) (a b : Mem ℕ) (k : ℕ) :=
  let i := k/2
  let x := g.1.1.2.2 i
  let d := max x (value g (a i) (b i))
  if k%2 = 1 then 2*x - d else d

theorem paid_axial (g : I → Data F) (h : Budget T) (v : ∀ i, Legs.time (g i).1 ≤ T i) :
    Paid F g (fun i => axial (g i)) T := by
  have y := paid_ends (F:=F) g h v
  let a := fun i => (g i).1
  let b := fun i => (a i,left (g i))
  have q (i) : ((a i).1.rows:ℝ) ≤ T i ∧ ((2*(a i).1.pairs:ℕ):ℝ) ≤ T i ∧
      ((a i).1.rows:ℝ)*((2*(a i).1.pairs:ℕ):ℝ) ≤ T i := by
    have l : ((a i).1.rows:ℝ)+1 ≤ ((a i).1.rows:ℝ)+1 := le_rfl
    have k : ((2*(a i).1.pairs:ℕ):ℝ)+1 ≤ 2*(a i).1.pairs+1 := by simp
    have m := mul_le_mul l k (by positivity) (by positivity)
    push_cast at m ⊢
    have f := m.trans (v i)
    have nr := Nat.cast_nonneg (α:=ℝ) (a i).1.rows
    have np := Nat.cast_nonneg (α:=ℝ) (a i).1.pairs
    constructor <;> [nlinarith; constructor <;> nlinarith]
  have x := Fixed.var (F:=F) (X:=Legs.Stage F)
  have z := Fixed.var (F:=F) (X:=Legs.Stage F × ℕ)
  have r := x.fst.fst.fst.fst
  have n := (Fixed.num 2).times x.fst.fst.fst.snd
  have mat := r.payRect n Legs.fixed_cell b h q
  have row := r.payTab (.int 0)
    ((Fixed.int 0).minus ((Fixed.num 2).scale (z.fst.fst.snd.get z.snd))) b h
    (fun i => (q i).1)
  let X := Data F × Mem ℕ × Mem ℕ
  have u : Fixed F (fun x : X => 2*x.1.1.1.pairs) := by circuit
  have w : Fixed F (fun x : X × ℕ => cost x.1.1 x.1.2.1 x.1.2.2 x.2) := by
    let e := Fixed.var (F:=F) (X:=X × ℕ)
    have i := e.snd.quot (.num 2)
    have t := e.fst.fst.fst.fst.snd.snd.get i
    have f := t.maxInt (fixed_value e.fst.fst (e.fst.snd.fst.get i) (e.fst.snd.snd.get i))
    exact Fixed.by_test ((e.snd.rem (.num 2)).eq (.num 1)) (((Fixed.num 2).scale t).minus f) f
  have col := u.payTab (.int 0) w (fun i => (g i,left (g i),right (g i))) h
    (fun i => (q i).2.1)
  have e := Paid.input.fst.pair y.fst
  exact (e.seq mat).pair ((e.seq row).pair ((Paid.input.pair y).seq col))

end Range
end NR15.Root.High
