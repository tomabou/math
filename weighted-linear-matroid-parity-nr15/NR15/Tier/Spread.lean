import NR15.Tier.Central
import NR15.Tier.Palette
import NR15.Matrix.Dynamic

/-! Apply an arbitrary sublist of the O3 family to external tests
by one rectangular multiplication plus linear input/output passes. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Trim
open NR53 NR15.Rect NR15.Tier.Stream
variable {F K : Type} [Field F] {n : ℕ} {X : Grid F} {a b : Mem ℕ}
  {z : K → ℕ} {c : Ids}

abbrev Spread (F : Type) := Ids × Grid F × Builder.Palette

def mainLeft (G : Grid F) (d : ℕ) (c : Ids) :=
  rectangle d c.1 (centerLeft G c)

def mainRight (v : Spread F) :=
  rectangle v.2.2.1.1 v.1.1 (centerRight v.2.1 v.2.2.1 v.1)

def central (G : Grid F) (d : ℕ) (v : Spread F) :=
  multiply (mainLeft G d v.2.2.1) (mainRight v) d v.2.2.1.1 v.1.1

def assembled (G H : Grid F) (d : ℕ) (v : Spread F) :=
  rectangle d v.1.1 (fun r j => let i := v.1.2 j
    H r j + piece G v.2.1 r i (v.2.2.2.1 i) + piece G v.2.1 r i (v.2.2.2.2 i))

def run (G : Grid F) (d : ℕ) (v : Spread F) := assembled G (central G d v) d v

theorem Shape.run_eq [Fintype K] (h : Shape n X a b z c)
    (G : Grid F) {d r : ℕ} (hr : r < d)
    {J : Ids} {j : ℕ} (u : j < J.1) (v : J.2 j < n) :
    run G d (J,X,c,a,b) r j = ∑ k, G r (z k) * X (J.2 j) (z k) := by
  rw [run,assembled,rectangle_in _ hr u,central,multiply_in hr u]
  apply Eq.trans _ (h.full_sum G r ⟨_,v⟩)
  apply congrArg₂ (· + ·) _ rfl
  apply congrArg₂ (· + ·) _ rfl
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mainLeft,rectangle_in _ hr t.isLt,mainRight,rectangle_in _ t.isLt u]
  rfl

abbrev Read (F : Type) := (ℕ × Grid F) × Spread F

variable {I : Type*} [DecidableEq F]
  {T : I → ℝ} (d : I → ℕ) (G : I → Grid F) (v : I → Spread F)
  (h : Budget T)

def read (i : I) : Read F := ((d i,G i),v i)

structure Area (d : I → ℕ) (v : I → Spread F) (T : I → ℝ) : Prop where
  rows : ∀ i, (d i:ℝ) ≤ T i
  mid : ∀ i, ((v i).2.2.1.1:ℝ) ≤ T i
  cols : ∀ i, ((v i).1.1:ℝ) ≤ T i
  left : ∀ i, (d i:ℝ)*(v i).2.2.1.1 ≤ T i
  right : ∀ i, ((v i).2.2.1.1:ℝ)*(v i).1.1 ≤ T i
  dst : ∀ i, (d i:ℝ)*(v i).1.1 ≤ T i

variable (room : Area d v T)
include h room

theorem paid_left : Paid F (read d G v)
    (fun i => mainLeft (G i) (d i) (v i).2.2.1) T := by
  have m : Paid F (read d G v) (fun i => lastSlot (v i).2.2.1) T :=
    paid_scan Fixed.right.snd.snd.fst.fst (Fixed.num 0).empty
      (show Fixed F (fun z : (Read F × ℕ) × Mem ℕ =>
        store z.2 (z.1.1.2.2.2.1.2 z.1.2) (z.1.2+1)) by circuit) _ h room.mid
  apply (Paid.input.pair m).seq
  exact Fixed.payRect Fixed.left.fst.fst Fixed.left.snd.snd.snd.fst.fst
    (show Fixed F (fun z : (((Read F × Mem ℕ) × ℕ) × ℕ) =>
      let k := z.1.1.1.2.2.2.1.2 z.2
      if z.1.1.2 k = z.2+1 then z.1.1.1.1.2 z.1.2 k else 0) by circuit)
    _ h (fun i => ⟨room.rows i,room.mid i,room.left i⟩)

theorem paid_right : Paid F (read d G v) (fun i => mainRight (v i)) T :=
  Fixed.payRect Fixed.right.snd.snd.fst.fst Fixed.right.fst.fst
    (show Fixed F (fun z : (Read F × ℕ) × ℕ =>
      z.1.1.2.2.1 (z.1.1.2.1.2 z.2) (z.1.1.2.2.2.1.2 z.1.2)) by circuit)
    _ h (fun i => ⟨room.mid i,room.cols i,room.right i⟩)

theorem paid_assembled (H : I → Grid F) :
    Paid F (fun i => (read d G v i,H i))
      (fun i => assembled (G i) (H i) (d i) (v i)) T :=
  Fixed.payRect Fixed.left.fst.fst Fixed.left.snd.fst.fst
    (show Fixed F (fun z : ((Read F × Grid F) × ℕ) × ℕ =>
      let j := z.1.1.1.2.1.2 z.2
      let u := z.1.1.1.2
      let g := z.1.1.1.1.2
      z.1.1.2 z.1.2 z.2 + piece g u.2.1 z.1.2 j (u.2.2.2.1 j) +
        piece g u.2.1 z.1.2 j (u.2.2.2.2 j)) by circuit)
    _ h (fun i => ⟨room.rows i,room.cols i,room.dst i⟩)

open OAI.LinearAlgebra.MatrixExponent.Rectangle (U)
variable {R : I → ℕ} {ε : ℝ} {x y z' : I → ℝ} {A : ℕ}

theorem paid_run (slack : 0 < ε) (pos : ∀ i, 0 < R i)
    (row : Side R d x A) (col : Side R (fun i => (v i).1.1) y A)
    (inner : Side R (fun i => (v i).2.2.1.1) z' A)
    (cap : ∀ i, (R i:ℝ)^(U (x i) (y i) (z' i) + ε) ≤ T i)
    (log : ∀ i, (logFactor (R i):ℝ) ≤ T i) :
    Paid F (fun i => (R i,read d G v i)) (fun i => run (G i) (d i) (v i)) T := by
  let p := Paid.input (F := F) (a := fun i => (R i,read d G v i)) (T := T)
  have c := dynamic slack pos row col inner cap log p.fst p.snd.fst.fst
    p.snd.snd.snd.snd.fst.fst p.snd.snd.fst.fst
    (p.snd.seq (paid_left d G v h room)) (p.snd.seq (paid_right d G v h room))
  exact (p.snd.pair c).seq (paid_assembled d G v h room _)

end NR15.Tier.Trim
