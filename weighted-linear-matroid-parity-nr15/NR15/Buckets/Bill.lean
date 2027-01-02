import NR15.Buckets.Tile
import NR53.SumTab
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Buckets

open NR53 NR15.Run NR15.WP NR15.Gate Finset
variable {F : Type} [Field F] [DecidableEq F] {X Y Z : Type} {I : Type*}
  {S : Finset ℕ} {i j k l n m q w b t u a d r v : ℕ} {g f p h : Mem ℕ}
  {δ τ C : ℝ} {e : Mem Bool} {β : Bool}
variable {x : Box} {α : Mem (ℕ × ℕ)}
open Root.Bands (count count_pos)
variable {kr : Batch.Kernel F X} {dr : Batch.Driver X} {sl : Span} {J : ListId}
  {η θ ρ W : ℝ} {dims : Batch.Dims}
variable {v₀ : Recipe X}

def Accept (δ : ℝ) (d : ℕ) (v : Recipe X) (i : ℕ) (T : ℝ) :=
  (v.2.1.2:ℝ)+1 ≤ T ∧ Gather.Charge δ d v.1.1.1 v.2.1.2 (v.2.2 i).1 T

def runs (kr : Batch.Kernel F X) (δ : ℝ) (d : ℕ) :
    Row (Recipe X) (Table F) :=
  fun v r T => 1 ≤ T ∧ r = run kr v ∧
    ∃ U : ℕ → ℝ, (∀ i < many v, Accept δ d v i (U i)) ∧ ∑ i ∈ range (many v), U i ≤ T

theorem bill_runs (kr : Batch.Kernel F X) (s : 0 < δ) (d : ℕ) :
    Bill F (runs kr δ d) := by
  apply Bill.uniform
  intro I a y T r
  have h : Budget T := fun i => (r i).1
  choose U v f using fun i => (r i).2.2
  have z (i) (j) (l : j < many (a i)) : 1 ≤ U i j :=
    le_trans (le_add_of_nonneg_left (by positivity)) (v i j l).1
  have q := (show Fixed F (@many X) by circuit).paid a h
  have x := (show Fixed F (fun _ : Recipe X => fun _ : ℕ => empty F) by circuit).paid a h
  let n := fun i => many (a i)
  have p : Budget (fun i : Tick n => U i.1 i.2.val) := fun i => z _ _ i.2.isLt
  have w := quick_piece.app (F:=F) (a:=fun j : Tick n => (a j.1,j.2.val)) p
    (fun j => le_trans (le_add_of_nonneg_right zero_le_one) (v _ _ j.2.isLt).1)
  let L := fun i j => Gather.pull kr (piece (a i) j)
  have u := w.seq (Bill.paid (Gather.reader kr d s) (b:=fun j : Tick n => L j.1 j.2.val)
    (T:=fun j => U j.1 j.2.val) (fun j => ⟨(v _ _ j.2.isLt).2,rfl⟩))
  exact (Paid.sumTab (n:=n) (f:=L) h z 1 (by simpa using f) q x u).congr
    fun j => (r j).2.1.symm

def price (δ : ℝ) (d : ℕ) (dims : Batch.Dims) (τ : ℝ) :=
  ∃ x y z W, Batch.Tile δ d dims x y z W ∧
    W ≤ (Batch.rowTile dims:ℝ)*Batch.colTile dims*τ

theorem price.accept (y : price δ d v₀.1.1.1 τ) (u : Batch.rowTile v₀.1.1.1 ≤ v₀.2.1.2)
    (p : 1 ≤ τ) (i : ℕ) :
    Accept δ d v₀ i
      (2*v₀.2.1.2*((v₀.2.2 i).1 + (Batch.colTile v₀.1.1.1:ℝ))*τ) := by
  obtain ⟨x₁,x₂,x₃,W,h,g⟩ := y
  have b := h.row.trans_le u
  have r₁ : (1:ℝ) ≤ v₀.2.1.2 := by exact_mod_cast b
  have r₂ : (1:ℝ) ≤ Batch.colTile v₀.1.1.1 := by exact_mod_cast h.col
  have r₃ : (1:ℝ) ≤ (v₀.2.2 i).1 + (Batch.colTile v₀.1.1.1:ℝ) := by linarith
  refine ⟨?_,x₁,x₂,x₃,W,h,?_⟩
  · exact (show (v₀.2.1.2:ℝ)+1 ≤ 2*v₀.2.1.2 by linarith).trans
      ((le_mul_of_one_le_right (by positivity) r₃).trans (le_mul_of_one_le_right (by positivity) p))
  let m := (v₀.2.2 i).1
  let k := Batch.colTile v₀.1.1.1
  have k₀ : count m k * k ≤ m+k := by
    rw [count,Nat.succ_mul];exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  let b₀ := v₀.2.1.2
  let r := Batch.rowTile v₀.1.1.1
  have one : (count b₀ r:ℝ) * r ≤ 2*b₀ := by exact_mod_cast Root.Bands.modest h.row u
  have two : (count m k:ℝ) * k ≤ m+k := by exact_mod_cast k₀
  have pos := zero_le_one.trans p
  unfold Batch.bill
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g
    (Nat.cast_nonneg (count m k))) (Nat.cast_nonneg (count b₀ r))) ?_
  exact le_trans (le_of_eq (by change (count b₀ r:ℝ) * (count m k * (↑r * ↑k * τ)) =
    (count b₀ r * (r:ℝ)) * (count m k * (k:ℝ)) * τ; ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul one two (by positivity) (by positivity)) pos)


end NR15.Buckets
