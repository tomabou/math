import NR53.InitLabPeriodLayout
import NR53.Front
import NR53.Cabinet
import NR53.PageProgram

/-! The supported price class, the pivot vector and every scalar contact are read with a fixed number of primitive operations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F} {w v : ℤ}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
open Recovery Recovery.Groups
variable {o : Mem Packing.Info} {val : Mem ℤ} {l₀ : Mem Pointer} {g₀ : Grid F}
namespace LayoutIn

section
variable {f : X → LayoutIn F} {i k : X → ℕ}

theorem fixed_get (q : Fixed F f) (v : Fixed F i) :
    Fixed F (fun z => (f z).get (i z)) :=
  Front.top_cost (q.snd.snd.fst.snd.get v)

theorem fixed_price (q : Fixed F f) (v : Fixed F i) :
    Fixed F (fun z => (f z).price (i z)) := by
  have h := q.snd.snd.fst
  have d := (h.snd.get v).fst.asInt
  have y := h.fst.get v
  exact Fixed.by_test (q.fst.snd.eq v) (y.minus d) (y.plus d)

theorem fixed_row (q : Fixed F f) (v : Fixed F i) :
    Fixed F (fun z => (f z).row (i z)) := by
  have t := (q.fst.snd.eq v).by_test (Fixed.lit 1) (Fixed.lit 0)
  exact Fixed.by_test ((fixed_price q q.fst.snd).sameInt (fixed_price q v))
    ((fixed_get q v).snd.snd.fst.add t) (Fixed.lit 0)

theorem fixed_value (q : Fixed F f) (v : Fixed F i) (g : Fixed F k) :
    Fixed F (fun z => (f z).value (i z) (k z)) := by
  have h := q.fst.fst
  exact Fixed.by_test (v.eq h) (fixed_row q g)
    (Fixed.by_test (g.eq h) ((Fixed.lit 0).sub (fixed_row q v))
      (Fixed.by_test (((fixed_price q v).plus (fixed_price q g)).sameInt (Fixed.int 0))
        (Front.edge_cost (fixed_get q v).snd.snd.snd v g) (.lit 0)))

end

/-! Pay for the whole physical input page with the same strip loops that complete the layout. No all-at-once matrix read is granted. -/
theorem paid (f : I → LayoutIn F) (h : ∀ i, Packing.area (f i).board ≤ T i) :
    Paid F f (fun i => (f i).page) T := by
  let a := fun i => (f i).board
  have v : ∀ i, Packing.area (a i) ≤ T i := h
  have b := Packing.page_budget v
  have g := Packing.page_cap v
  have x := Fixed.var (F:=F) (X:=LayoutIn F)
  have y := Fixed.var (F:=F) (X:=LayoutIn F × ℕ)
  have z := Fixed.var (F:=F) (X:=(LayoutIn F × ℕ) × ℕ)
  have p := y.fst.snd.fst
  have t := (p.fst.get y.snd).pair ((p.snd.fst.get y.snd).pair (p.snd.snd.get y.snd))
  have q := x.fst.fst.payTab ((Fixed.num 0).pair ((Fixed.bit false).pair (.bit false))) t f b g
  have n := ((x.fst.fst.pair x.fst.fst).paid f b).pair q
  have r : Paid F f a T := n.seq (Packing.pay_board _ b g)
  have w := x.fst.fst.payTab (Fixed.int 0) (fixed_price y.fst y.snd) f b g
  have y₀ := (x.snd.fst.snd.snd.get x.fst.snd).neg
  have u := (y₀.pair (x.fst.snd.pair x.snd.snd.snd)).paid f b
  exact (r.pair (Paid.input.pair (w.pair u))).seq
    (Packing.pay_inner a f v (fixed_value z.fst.fst z.fst.snd z.snd) _ _ _ _)

end LayoutIn

end NR53.Branched.Rescan.Period
