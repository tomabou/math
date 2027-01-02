import NR15.Flag.OracleProgram

/-! Sparse book access for one or many steps. The only non-local
materialization is the pair of finite masks used in the real pivot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Oracle
open NR53 NR53.Branched NR53.Branched.Window NR53.Recovery
open NR53.Packing NR53.Ordinary NR53.Substitute.Pool
open NR53.Branched.Restitch
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {V : I → Reading F} {T : I → ℝ} {Z : I → Region} {D : I → Slim.Start F}

def out (d : 0 < δ) (v : Reading F) := (masks F).copy (span v) (reply d v.plan)

theorem out_correct {v : Reading F} {h : ℕ} {E : Mat F v.rows v.pairs} {w : Fin v.pairs → ℤ}
    {P : NR53.Prices v.rows h} (d : 0 < δ) (g : v.Fits E w P) :
    Correct E w P v.2.2.1 (out d v) v.2.2.2.2.2 (gain v.plan) := by
  have a : chosen v.pairs (out d v).1 = chosen v.pairs (reply d v.plan).1 :=
    keep_choice (n:=span v) (Nat.le_add_left _ _) (fun i t => ite_eq_left t)
  have b : chosen v.rows (out d v).2 = chosen v.rows (reply d v.plan).2 :=
    keep_choice (n:=span v) (Nat.le_add_right _ _) (fun i t => ite_eq_left t)
  obtain ⟨j,_,_,_,_,k⟩ := g
  unfold Correct
  simp only [a,b]
  exact (decoded d k j.pos).1

structure Fits (δ : ℝ) (v : Reading F) (s : Slim.Start F) (z : Region) (t : ℝ) : Prop where
  slots : Access v s
  ready : legal v.plan z
  fits : Fit δ v.plan z t
  store : Slim.bookCost s.1 ≤ t
  initial : v.time ≤ t
  span : (Window.span v:ℝ)+1 ≤ t

theorem run (d : 0 < δ) (p : ∀ i, Fits δ (V i) (D i) (Z i) (T i)) (Q : I → ℕ) :
    Paced F (fun i => (plain (V i),D i)) (fun i => out d (V i))
      (fun i => T i*(1+Slim.tariff (D i).1)) Q := by
  let a := fun i => (plain (V i),D i)
  let w := fun i => ((a i,Slim.indexed (D i)),
    (Restitch.rebuild (D i).1.1.1.1 (D i).2.1 (D i).2.2).2.2)
  have e := fun i => (p i).store
  have j := fun i => (p i).slots
  have h := Paid.input (F:=F) (a:=w) (T:=T)
  have l := (h.fst.snd.fst.seq ((Slim.pay_fronts (fun i => Slim.build (D i))).mono e))
  have t : Paid F w (fun i => reduced (V i)) T := by
    refine ((h.fst.fst.fst.pair l).pair h.snd).congr (fun i => ?_)
    unfold reduced
    rw [(j i).fronts,(j i).stack]
  have b : Budget T := fun i => (Reading.budget _).trans (p i).initial
  have y := Paid.input (F:=F) (a:=a) (T:=T)
  have x := Fixed.var (F:=F) (X:=ℕ × ℕ)
  have n : Paid F a (fun i => span (V i)) T :=
    y.fst.snd.fst.thenFixed (x.fst.inc x.snd) b
  have g := t.seq ((pay_reduced V).mono (fun i => (p i).initial))
  exact Slim.with_book (masks F) a D (fun i => (j i).fits) e
    (fun i => (p i).span) y.snd n
    (g.seq (paid d (fun i => (p i).ready) (fun i => (p i).fits))) Q

end NR15.Flag.Oracle

