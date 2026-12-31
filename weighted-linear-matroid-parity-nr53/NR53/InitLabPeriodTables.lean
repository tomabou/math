import NR53.InitLabPeriodScalar
import NR53.Preimages
import NR53.SeatsCount
import NR53.EnumLabels

/-! Read both endpoint prices by undoing the signed stretches of the already identified ancestors. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Phys.Bands Phys.Bands.Level
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    {n D d e u r m N t : ℕ} {x : Cabinet F} {h : Pile F} {i j k a b : Fin n}

abbrev Line (F : Type) := (ℕ × ℕ) × Cabinet F
abbrev Item := ℕ × ℕ × ℕ × ℤ × ℤ

def point (v : Line F) (i : ℕ) : Item :=
  let y := v.2
  let D := v.1.2
  let d := cutDepth D (y.2 i)
  (d,cutName v.1.1 D y i,pathLength (y.2 i) d,priceAt y d i,priceAt y (d+1) i)

theorem pay_price (x : I → (Cabinet F × ℕ) × ℕ)
    (b : Budget T) (l : ∀ i, ((x i).2:ℝ) ≤ T i) :
    Paid F x (fun i => priceAt (x i).1.1 (x i).2 (x i).1.2) T := by
  have a := Fixed.var (F:=F) (X:=(Cabinet F × ℕ) × ℕ)
  have v := Fixed.var (F:=F) (X:=(((Cabinet F × ℕ) × ℕ) × ℕ) × ℤ)
  have y := v.fst.fst.fst
  have d := v.fst.snd
  have c := Phys.Roll.bill_adjust y.snd (fixed_label y.fst y.snd d)
    (fixed_length (y.fst.snd.get y.snd) d)
  exact (a.snd.payScan (a.fst.fst.fst.fst.fst.snd.get a.fst.snd)
    (v.snd.plus c) x b l).congr (fun _ => price_scan _ _ _)

theorem pay_point (x : I → Line F × ℕ)
    (b : Budget T) (l : ∀ i, ((4*(x i).1.1.2+2:ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => point (x i).1 (x i).2) T := by
  have z := Fixed.var (F:=F) (X:=Line F × ℕ)
  have v := Fixed.var (F:=F) (X:=((Line F × ℕ) × ℕ) × ℕ × ℕ)
  have y := v.fst.fst
  have a := (Fixed.num 4).times z.fst.fst.snd
  have p : Paid F x (fun i => measure (x i).1.1.2 ((x i).1.2.2 (x i).2)
      (4*(x i).1.1.2+1)) T :=
    (a.inc (.num 1)).payScan ((Fixed.num 0).pair (.num 0))
      (fixed_descend (y.fst.snd.snd.get y.snd) y.fst.fst.snd v.snd)
      x b (fun i => le_trans (Nat.cast_le.mpr (Nat.le_succ _)) (l i))
  have c (i) : cutDepth (x i).1.1.2 ((x i).1.2.2 (x i).2) + 1 ≤ 4*(x i).1.1.2+2 :=
    Nat.succ_le_succ (scan_depth _ _ _)
  have e := Fixed.var (F:=F) (X:=(Line F × ℕ) × ℕ)
  have r := ((z.paid x b).pair p.fst).thenFixed
    (Fixed.by_test (e.snd.lt (e.fst.fst.snd.snd.get e.fst.snd).snd.fst)
      (fixed_label e.fst.fst.snd e.fst.snd e.snd) e.fst.fst.fst.fst) b
  have w := (z.fst.snd.pair z.snd).paid x b
  refine p.fst.pair (r.pair ((p.snd.congr (fun i => (measure_ok _ _ _).2.1)).pair ?_))
  exact ((w.pair p.fst).seq (pay_price _ b
    (fun i => (Nat.cast_le.mpr (Nat.le_of_succ_le (c i))).trans (l i)))).pair
    ((w.pair (p.fst.thenFixed (Fixed.var.inc (.num 1)) b)).seq
      (pay_price _ b (fun i => (Nat.cast_le.mpr (c i)).trans (l i))))

/-! Each axis reads at most four times the period threshold plus two successive levels. -/
def points (v : Line F) := tab ((0,0,0,0,0) : Item) v.1.1 (point v)

theorem pay_points (x : I → Line F) (b : Budget T)
    (w : ∀ i, ((x i).1.1:ℝ) * ((4*(x i).1.2+2:ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => points (x i)) T := by
  let U := fun i => ((4*(x i).1.2+2:ℕ):ℝ)
  have u : Budget U := Budget.of_nat (by intro i;omega)
  have z := Fixed.var (F:=F) (X:=Line F)
  have h : Fixed F (fun _ : Line F => ((0,0,0,0,0) : Item)) :=
    (Fixed.num 0).pair ((Fixed.num 0).pair ((Fixed.num 0).pair
      ((Fixed.int 0).pair (Fixed.int 0))))
  apply Paid.tabulate (n:=fun i => (x i).1.1) (f:=fun i => point (x i))
    b u 1 (by simpa [U] using w) (z.fst.fst.paid x b) (h.paid x b)
  exact pay_point _ (fun j => u j.1) (fun _ => le_rfl)

/-! Keep the endpoint prices and all owner arrays at the entrance. Only roots have mask bits. Each row contributes to a single histogram entry. -/
section

abbrev Tables := Mem ℕ × Mem ℕ × Mem ℕ × Mem ℤ × Mem ℤ × Mem ℕ × Mem Bool × Mem Bool ×
  Ids × Ids × Mem Ids

namespace Tables
def depths (a : Tables) := a.1
def owners (a : Tables) := a.2.1
def totals (a : Tables) := a.2.2.1
def outs (a : Tables) := a.2.2.2.1
def ins (a : Tables) := a.2.2.2.2.1
def populations (a : Tables) := a.2.2.2.2.2.1
def virtualMask (a : Tables) := a.2.2.2.2.2.2.2.1
def leaves (a : Tables) := a.2.2.2.2.2.2.2.2.2.1
def axes (a : Tables) := a.2.2.2.2.2.2.2.2.2.2
end Tables

def roots (n : ℕ) (f : Mem ℕ) := tab false n (fun i => decide (f i = i))

def heavy (n H : ℕ) (f : Mem ℕ) (c : Mem ℕ) :=
  tab false n (fun i => decide (f i = i) && decide (4*H ≤ c i))

def tables (n r D H : ℕ) (x : Cabinet F) : Tables :=
  let v : Line F := ((n,D),x)
  let f := tab 0 n (cutName n D x)
  let c := (Nested.Seats.counts f r).1
  let w := roots n f
  let l := heavy n H f c
  (tab 0 n (fun i => (point v i).1),f,tab 0 n (fun i => (point v i).2.2.1),
    tab 0 n (fun i => (point v i).2.2.2.1),tab 0 n (fun i => (point v i).2.2.2.2),
    c,w,l,enumerate w n,enumerate l n,preimages f n)

abbrev Query (F : Type) := Line F × ℕ × ℕ

def prepare (v : Query F) := tables v.1.1.1 v.2.1 v.1.1.2 v.2.2 v.1.2

end

end NR53.Branched.Rescan.Period
