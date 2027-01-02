import NR15.Root.BandShape

/-! Simultaneous tiling in the two outer dimensions. No runtime
exponents or prices are passed to the underlying matrix algorithm. -/
set_option autoImplicit false
namespace NR15.Root.Bands
open NR53
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U)
variable {I : Type*} {F X : Type} [Field F] [DecidableEq F]
  {input : I → X} {T W x y z : I → ℝ} {ε : ℝ}
  {r rows cols inner width size : I → ℕ} {d : ℕ}
  {a f : I → Grid F}

structure Tiles (r rows cols inner width size : I → ℕ) (x y z W T : I → ℝ)
    (d : ℕ) (ε : ℝ) : Prop where
  slack : 0 < ε
  pos : ∀ i, 0 < r i
  dim : ∀ i, 0 < width i
  piece : ∀ i, 0 < size i
  row : Rect.Side r width x d
  col : Rect.Side r size y d
  mid : Rect.Side r inner z d
  cap : ∀ i, (r i:ℝ)^(U (y i) (x i) (z i) + ε) ≤ W i
  log : ∀ i, (logFactor (r i):ℝ) ≤ W i
  total : ∀ i, count (rows i) (width i) * (count (cols i) (size i) * W i) ≤ T i

namespace Tiles
variable (h : Tiles r rows cols inner width size x y z W T d ε)
include h

theorem single : Shape r cols width inner size y x z W
    (fun i => count (cols i) (size i) * W i) d ε :=
  ⟨h.slack,h.pos,h.piece,h.col,h.row,h.mid,h.cap,h.log,fun _ => le_rfl⟩

theorem budget : Budget T :=
  ((Budget.of_nat (fun i => count_pos (rows i) (width i))).mul
    h.single.budget).grow h.total

theorem areas : Box rows cols T ∧ Box rows inner T ∧ Box inner cols T := by
  obtain ⟨a,b,c⟩ := h.single.areas
  refine ⟨bigger h.dim h.single.budget h.total a.flip,
    bigger h.dim h.single.budget h.total c.flip,?_⟩
  have l (i) : count (cols i) (size i) * W i ≤ T i :=
    (le_mul_of_one_le_left (h.single.budget.nonneg i)
      (show (1:ℝ) ≤ count (rows i) (width i) by exact_mod_cast count_pos ..)).trans (h.total i)
  exact fun i => ⟨(b.flip i).1.trans (l i),(b.flip i).2.1.trans (l i),(b.flip i).2.2.trans (l i)⟩

theorem multiply (hr : Paid F input r T) (hn : Paid F input rows T)
    (hw : Paid F input width T) (hs : Paid F input size T)
    (hl : Paid F input inner T) (hm : Paid F input cols T)
    (ha : Paid F input a T) (hf : Paid F input f T) :
    Paid F input (fun i => Rect.multiply (a i) (f i) (rows i) (inner i) (cols i)) T := by
  let U := fun i => count (cols i) (size i) * W i
  let n := fun i => count (rows i) (width i)
  have budget : Budget U := h.single.budget
  have bt := h.budget
  let H := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × Grid F × Grid F
  let v : I → H := fun i => ((r i,rows i,width i,inner i,cols i,size i),a i,f i)
  have inp : Paid F input v T :=
    (hr.pair (hn.pair (hw.pair (hl.pair (hm.pair hs))))).pair (ha.pair hf)
  have t := Fixed.var (F := F) (X := H)
  have num : Paid F v n T := ((t.fst.snd.fst.quot t.fst.snd.snd.fst).inc (.num 1)).paid v bt
  have base : Paid F v (fun _ => Formula.zeroGrid F) T := (Fixed.lit 0).empty.empty.paid v bt
  have data : Paid F v (fun i => tab (Formula.zeroGrid F) (n i)
      (band (a i) (f i) (width i) (inner i) (cols i))) T := by
    apply Paid.tabulate (f := fun i => band (a i) (f i) (width i) (inner i) (cols i))
      bt budget 1 (by simpa using h.total) num base
    let g := fun j : Tick n => j.1
    have k := Paid.input (F := F) (a := fun j : Tick n => (v j.1,j.2.val))
      (T := fun j => U j.1)
    have src := k.fst.fst
    have len := src.snd.snd
    have copy := pay_tile (budget.pull g) (fun j => h.single.areas.2.2.flip j.1)
      len.fst len.snd.fst k.fst.snd.fst k.snd
    have w : Shape (fun i => r (g i)) (fun i => cols (g i)) (fun i => width (g i))
        (fun i => inner (g i)) (fun i => size (g i)) (fun i => y (g i)) (fun i => x (g i))
        (fun i => z (g i)) (fun i => W (g i)) (fun i => U (g i)) d ε :=
      ⟨h.slack,fun _ => h.pos _,fun _ => h.piece _,pull h.col g,pull h.row g,pull h.mid g,
        fun _ => h.cap _,fun _ => h.log _,fun _ => le_rfl⟩
    exact w.wide src.fst len.fst len.snd.snd.snd len.snd.fst len.snd.snd.fst copy k.fst.snd.snd
  exact (pay_collect bt h.areas.1 hn hm hw (inp.seq data)).congr
    (fun i => correct _ _ _ _ _ (h.dim i))

end Tiles
end NR15.Root.Bands
