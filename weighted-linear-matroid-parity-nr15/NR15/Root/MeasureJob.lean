import NR15.Root.MeasureGood
import NR15.Root.TaxJob
import NR15.Band.Select

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Measure
open NR53 NR15.Run Finset NR15.Band Real
open NR15.Gate.Track (Context Running Level Tariff Cache potential escrow)
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F : Type} [Field F] [DecidableEq F]
    {N Q G R H Z g W W' m n i j k p q t T : ℕ} {ε z z' η η₁ η₂ η' : ℝ}
    {c : Gate.Board} {a : Cache F} {D D' : Port.Factors F} {P : Finset ℕ}

variable {s r a d L b ℓ : ℕ} {u v C : ℝ}
open NR15.Root.Board (Phase.budget)

variable (h : Good N R g ε)

open Board

abbrev Request (F : Type) := (Port.View F × ℕ) × ℕ × ℕ

def data (x : Request F × ℕ) : Band.Data :=
  let n := 64*x.2
  let g := x.1.2.2
  let r := x.1.2.1
  Band.baseData (x.1.1.2 * n) (r*n) (if g^5 < r then g else g*n) n

theorem fixed_data : Fixed F (data (F:=F)) := by
  have x := Fixed.var (F:=F) (X:=Request F × ℕ)
  have a : Fixed F (fun x : Request F × ℕ => 64*x.2) := by circuit
  have b : Fixed F (fun x : Request F × ℕ => ((x.1.1.2*(64*x.2)),x.1.2.1*(64*x.2))) :=
    by circuit
  exact b.pair ((Fixed.by_test ((x.fst.snd.snd.seq (Short.power 5)).lt x.fst.snd.fst)
    x.fst.snd.snd (show Fixed F (fun x : Request F × ℕ => x.1.2.2*(64*x.2)) by circuit)).pair a)

def ready (x : Request F) :=
  Tax.pack x.1.1 (kit (up x.1.2) (dark x.1.2 x.2.1) (trials x.1.2 x.2.1 x.2.2)
    (pad x.1.2)) x.2.1 x.2.2

def start (F : Type) [Field F] [DecidableEq F] (ε : ℝ) :
    Job F (Request F) (Tax.Info F) where
  Runs x y n := Good x.1.2 x.2.1 x.2.2 ε ∧ y = ready x ∧ up x.1.2+1 ≤ n
  pos w := Nat.succ_pos _ |>.trans_le w.2.2
  mono w a := ⟨w.1,w.2.1,w.2.2.trans a⟩
  pay := by
    apply Bill.uniform
    intro I x y T h
    choose n p t using h
    have bound (i) : (up (x i).1.2:ℝ)+1 ≤ T i := by
      exact le_trans (by exact_mod_cast (p i).2.2) (t i)
    have b : Budget T := fun i => le_trans (le_add_of_nonneg_left (by positivity)) (bound i)
    have l := (show Fixed F (fun x : Request F => x.1.2) by circuit).asInt
    have z := (l.paid x b).seq (paid_log F (fun i => (x i).1.2) b (fun i => by
      apply le_trans _ (bound i)
      have a := (p i).1
      have h : 1 ≤ (x i).1.2 := a.toScale.pos.le.trans a.room
      have s := Nat.mul_le_mul_left (x i).1.2 (pad_large (x i).1.2)
      exact_mod_cast (show logFactor (x i).1.2 ≤ up (x i).1.2+1 by
        have z : logFactor (x i).1.2 ≤ (x i).1.2 + 2 := Nat.log_le_self ..
        unfold up;omega)))
    have w := (Paid.input.pair z).thenFixed fixed_data b
    have a (i) := (p i).1.basis
    have g := paid_kit F (N:=fun i => up (x i).1.2) (R:=fun i => dark (x i).1.2 (x i).2.1)
      (G:=fun i => trials (x i).1.2 (x i).2.1 (x i).2.2) (h:=fun i => pad (x i).1.2)
      (T:=T) (fun i => (a i).posG) (fun i => (a i).limit)
      (fun i => (add_le_add_left (Nat.cast_le.mpr (a i).fit) 1).trans (bound i))
    have u := w.seq g
    exact (((Paid.input.fst.fst.pair u).pair Paid.input.snd)).congr fun i => (p i).2.1.symm

end NR15.Root.Measure
