import NR53.InitLabPeriodWalkData
import NR53.Cabinet
import NR53.InitLabPeriodPayLayout
import NR53.BranchesPaid

/-! After the parent buckets have been formed, reading a child pointer, scalar prices and old stack cells takes a fixed number of operations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  open Matrix Bands
open scoped Classical
open Recovery Recovery.Labels Substitute Substitute.Pool
namespace WalkData

section
variable (z : WalkData F) (bins : Mem Ids)

def flag (j : ℕ) :=
  decide (2 < (bins j).1) && decide (z.marks j < (z.piles j).2.1)

def partner (j : ℕ) :=
  let b := (bins j).2
  if b 0 = j then b 1 else b 0

def pointer (j : ℕ) : Pointer :=
  if flag z bins j then (true,z.address j,0)
  else if (bins j).1 < 3 then (false,z.label j,partner bins j)
  else (false,if z.covers j then z.limit else z.limit+1,z.address j)

def packed (j : ℕ) : Recovery.Page F :=
  Gate.entry (z.stack.2.2 0) z.originals
    (if z.covers j then bins j else (z.mass,fun _ => 0))
    (z.stack.2.1 j (z.marks j)).head

def into (i : ℕ) := flag z bins (z.owner i)
def intoPin (i : ℕ) := if into z bins i then (Pile.top (z.piles i)).2.1 else z.owner i
def intoPrice (i : ℕ) :=
  let t := ((z.piles i).1 : ℤ)
  if into z bins i then
    if z.owner i = i then z.prices i - t else z.prices i + t
  else z.prices i

def intoPile (i : ℕ) := if into z bins i then Pile.pop (z.piles i) else z.piles i

variable {f : X → WalkData F} {w : X → Mem Ids} {j : X → ℕ}
  (v : Fixed F f) (b : Fixed F w) (i : Fixed F j)
include v b i

theorem fixed_flag :
    Fixed F (fun x => flag (f x) (w x) (j x)) :=
  ((Fixed.num 2).lt (b.get i).fst).both
    ((v.fst.snd.fst.snd.fst.get i).lt (v.snd.snd.snd.snd.get i).snd.fst)

theorem fixed_write :
    Fixed F (fun x => decide ((f x).owner (j x) = j x) && flag (f x) (w x) (j x)) :=
  ((v.snd.snd.fst.get i).eq i).both (fixed_flag v b i)

theorem fixed_packed :
    Fixed F (fun x => packed (f x) (w x) (j x)) := by
  have h := v.fst.snd.snd
  have y := (v.fst.snd.fst.snd.snd.fst.get i).branch (b.get i)
    (v.fst.fst.snd.fst.pair (Fixed.num 0).empty)
  exact Gate.fixed_entry (h.snd.snd.get (.num 0)) v.fst.fst.fst.snd y
    (((h.snd.fst.get i).get (v.fst.snd.fst.snd.fst.get i)).fst.snd)

theorem fixed_pointer :
    Fixed F (fun x => pointer (f x) (w x) (j x)) := by
  have n := v.fst.fst.fst.snd.inc v.fst.fst.fst.fst
  have x := v.snd.snd.snd.snd.get i
  have y := (Fixed.num 0).eq x.snd.fst
  have g := v.fst.snd.fst.snd.snd.snd.get
    (y.by_test i (x.snd.snd.get (.num 0)).snd.fst)
  have a := v.snd.fst.inc i
  have r := (b.get i).snd
  have f₀ := (r.get (.num 0)).eq i
  have o := f₀.by_test (r.get (.num 1)) (r.get (.num 0))
  have m := (v.fst.snd.fst.snd.snd.fst.get i).branch n (n.inc (.num 1))
  exact (fixed_flag v b i).branch
    ((Fixed.bit true).pair (a.pair (.num 0)))
    (((b.get i).fst.lt (.num 3)).by_test ((Fixed.bit false).pair (g.pair o))
      ((Fixed.bit false).pair (m.pair a)))

theorem fixed_into :
    Fixed F (fun x => into (f x) (w x) (j x)) :=
  fixed_flag v b (v.snd.snd.fst.get i)

theorem fixed_intoPin :
    Fixed F (fun x => intoPin (f x) (w x) (j x)) :=
  (fixed_into v b i).branch (Front.top_cost (v.snd.snd.snd.snd.get i)).snd.fst
    (v.snd.snd.fst.get i)

theorem fixed_intoPrice :
    Fixed F (fun x => intoPrice (f x) (w x) (j x)) := by
  have g := v.snd.snd.snd.fst.get i
  have h := (v.snd.snd.snd.snd.get i).fst.asInt
  exact (fixed_into v b i).branch (((v.snd.snd.fst.get i).eq i).by_test
    (g.minus h) (g.plus h)) g

theorem fixed_intoPile :
    Fixed F (fun x => intoPile (f x) (w x) (j x)) := by
  have h := v.snd.snd.snd.snd.get i
  have p := (Front.top_cost h).fst.pair ((h.snd.fst.dec (.num 1)).pair h.snd.snd)
  exact (fixed_into v b i).branch p h

end

/-! All pointers and the next layer require only a constant number of scans at the current width. -/
section
variable (f : I → WalkData F) (g : Budget T) (b : ∀ i, ((f i).size:ℝ) ≤ T i)

include g b

theorem pay_bins :
    Paid F f (fun i => (f i).bins) T := by
  have v := Fixed.var (F:=F) (X:=WalkData F)
  have u := Fixed.var (F:=F) (X:=WalkData F × ℕ)
  exact v.fst.fst.fst.fst.preimages (u.fst.snd.snd.fst.get u.snd) f g b

theorem pay_refs :
    Paid F f (fun i => (f i).references) T := by
  have h := Paid.input.pair (pay_bins f g b)
  have v := Fixed.var (F:=F) (X:=WalkData F × Mem Ids)
  have u := Fixed.var (F:=F) (X:=(WalkData F × Mem Ids) × ℕ)
  exact h.seq (v.fst.fst.fst.fst.fst.payTab
    ((Fixed.bit false).pair ((Fixed.num 0).pair (.num 0)))
    (fixed_pointer u.fst.fst u.fst.snd u.snd) _ g b)

theorem pay_advance : Paid F f (fun i => (f i).advance) T := by
  have h := Paid.input.pair (pay_bins f g b)
  have v := Fixed.var (F:=F) (X:=WalkData F × Mem Ids)
  have u := Fixed.var (F:=F) (X:=(WalkData F × Mem Ids) × ℕ)
  have n := v.fst.fst.fst.fst.fst
  have w := n.payTab (Fixed.num 0) (fixed_intoPin u.fst.fst u.fst.snd u.snd)
    (fun i => (f i,(f i).bins)) g b
  have a := n.payTab (Fixed.int 0) (fixed_intoPrice u.fst.fst u.fst.snd u.snd)
    (fun i => (f i,(f i).bins)) g b
  have c := n.payTab (Fixed.var.seq blank_cost) (fixed_intoPile u.fst.fst u.fst.snd u.snd)
    (fun i => (f i,(f i).bins)) g b
  exact h.seq (Paid.input.fst.fst.pair
    (((v.fst.snd.fst.inc n).paid _ g).pair (w.pair (a.pair c))))

end

/-! The cost of an open directory slot includes its row table, all copied columns and all child pointers. -/
theorem pay_layout (f : I → WalkData F) (j : I → ℕ) (g : Budget T)
    (b : ∀ i, ((f i).size:ℝ) ≤ T i) :
    Paid F (fun i => (f i,j i)) (fun i => (f i).layout (j i)) T := by
  have x := Fixed.var (F:=F) (X:=WalkData F × ℕ)
  have w := Fixed.var (F:=F) (X:=(WalkData F × ℕ) × ℕ)
  have v := x.paid (fun i => (f i,j i)) g
  have k := v.fst.seq (pay_advance f g b)
  have n := x.fst.fst.fst.fst.fst
  have r := n.payTab (Fixed.bit false)
    ((w.fst.fst.snd.snd.fst.get w.snd).eq w.fst.snd) (fun i => (f i,j i)) g b
  exact ((n.pair x.snd).paid _ g).pair
    ((k.snd.snd.fst.pair (r.pair v.fst.fst.snd.fst.fst)).pair
      (v.fst.snd.snd.snd.pair (k.seq (pay_refs _ g b))))

theorem pay_page (f : I → WalkData F) (j : I → ℕ) (g : Budget T)
    (b : ∀ i, (f i).writeHere (j i) = true →
      ((f i).size:ℝ) ≤ T i ∧ Packing.area ((f i).layout (j i)).board ≤ T i) :
    Paid F (fun i => ((f i,(f i).bins),j i)) (fun i => (f i).page (j i)) T := by
  have v := Fixed.var (F:=F) (X:=(WalkData F × Mem Ids) × ℕ)
  let w := fun i => ((f i,(f i).bins),j i)
  let p := fun i => (f i).writeHere (j i)
  apply Paid.choose (t:=p) (b:=fun i => ((f i).layout (j i)).page)
    (d:=fun i => (f i).closed (j i)) g
    ((fixed_write v.fst.fst v.fst.snd v.snd).paid w g)
  · let J := {i // p i = true}
    have u : Budget (fun i : J => T i.val) := fun i => g i.val
    have h := (v.fst.fst.pair v.snd).paid (fun i : J => w i.val) u
    have a := h.seq (pay_layout (fun i : J => f i.val) (fun i => j i.val)
      u (fun i => (b _ i.property).1))
    exact a.seq (LayoutIn.paid (fun i : J => (f i.val).layout (j i.val))
      (fun i => (b _ i.property).2))
  · exact (fixed_packed v.fst.fst v.fst.snd v.snd).paid
      (fun i : {i // p i = false} => w i.val) (fun i => g i.val)

/-! Each open page is charged to its own rows, which are disjoint at a fixed depth. -/
section
variable (z : WalkData F)

def bank (j : ℕ) := Bands.rows (fun i : Fin z.size => z.sides i.val)
  {i | z.owner i.val = j}
def pool := Bands.rows (fun i : Fin z.size => z.sides i.val) Set.univ

def priceAt (j : ℕ) : ℝ := 1 + 4 * ((z.size:ℝ)+2) * (z.bank j).card
def price : ℝ := ((z.size:ℝ)+2) * (z.pool.card+1 : ℝ)
def Chargeable : Prop := ∀ j, j < z.size → z.writeHere j = true →
    (z.size:ℝ) ≤ z.priceAt j ∧ Packing.area (z.layout j).board ≤ z.priceAt j

theorem bound_rows :
    ∑ j ∈ range z.size, (z.bank j).card ≤ z.pool.card := by
  have d : (↑(range z.size) : Set ℕ).PairwiseDisjoint z.bank := by
    intro i _ k _ h
    apply disjoint_left.mpr
    intro j t u
    exact h (Eq.trans (Eq.symm (show z.owner j.val = i from (in_rows.mp t).1))
      (show z.owner j.val = k from (in_rows.mp u).1))
  rw [← card_biUnion d]
  apply card_le_card
  intro j h
  obtain ⟨i,_,e⟩ := mem_biUnion.mp h
  exact in_rows.mpr ⟨Set.mem_univ _,(in_rows.mp e).2⟩

theorem one_price (j : ℕ) : 1 ≤ z.priceAt j := by
  unfold priceAt
  exact le_add_of_nonneg_right (by positivity)

theorem sum_prices : ∑ j ∈ range z.size, z.priceAt j ≤ 4*z.price := by
  simp only [priceAt,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one,
    ← Nat.cast_sum]
  have b := Nat.cast_le (α:=ℝ) |>.mpr z.bound_rows
  have e := mul_le_mul_of_nonneg_left b (show 0 ≤ 4*((z.size:ℝ)+2) by positivity)
  unfold price
  linarith [Nat.cast_nonneg (α:=ℝ) z.size]

end

end WalkData

end NR53.Branched.Rescan.Period
