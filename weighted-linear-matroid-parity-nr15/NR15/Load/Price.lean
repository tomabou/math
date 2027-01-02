import NR15.Load.Kernel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP

open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}

open Run.Flow 
open Root.Bands (Tiles count Box)
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U)
namespace Batch
variable {P₀ : Type} {B : ℕ} {m₀ : Msg F} {l₀ l₁ : List (Msg F)}
  {cfg : Params} {buf : Mem (Msg F)} {fuel : P₀}
  {ρ K ε W : ℝ} {dims : ℕ × ℕ × ℕ × ℕ}

variable {d : ℕ} {cost L₀ L₁ : I → ℝ} {work : I → Work P₀}
  {x₀ x₁ x₂ : I → ℝ} {driver : Driver P₀} {data₀ : I → Mem (Msg F)}


def bill (dims : Dims) (n m : ℕ) (W : ℝ) :=
  (count n (rowTile dims):ℝ) * (count m (colTile dims) * W)

structure Tile (ε : ℝ) (d : ℕ) (dims : Dims) (x y z W : ℝ) : Prop where
  pos : 0 < box dims
  row : 0 < rowTile dims
  col : 0 < colTile dims
  xx : 0 ≤ x ∧ x ≤ d ∧ (rowTile dims:ℝ) ≤ (box dims:ℝ)^x
  yy : 0 ≤ y ∧ y ≤ d ∧ (colTile dims:ℝ) ≤ (box dims:ℝ)^y
  zz : 0 ≤ z ∧ z ≤ d ∧ (inner dims:ℝ) ≤ (box dims:ℝ)^z
  cap : (box dims:ℝ) ^ (U y x z + ε) ≤ W
  log : (logFactor (box dims):ℝ) ≤ W

theorem tiles (slack : 0 < ε)
    (z : ∀ i, Tile ε d (work i).1.1.1 (x₀ i) (x₁ i) (x₂ i) (L₀ i))
    (p : ∀ i, bill (work i).1.1.1 (work i).1.2.1 (work i).2.1 (L₀ i) ≤ cost i) :
    Tiles (fun i => box (work i).1.1.1) (fun i => (work i).1.2.1)
      (fun i => (work i).2.1) (fun i => inner (work i).1.1.1)
      (fun i => rowTile (work i).1.1.1) (fun i => colTile (work i).1.1.1)
      x₀ x₁ x₂ L₀ cost d ε :=
  ⟨slack,fun i => (z i).pos,fun i => (z i).row,fun i => (z i).col,
    ⟨fun i => (z i).xx.1,fun i => (z i).xx.2.1,fun i => (z i).xx.2.2⟩,
    ⟨fun i => (z i).yy.1,fun i => (z i).yy.2.1,fun i => (z i).yy.2.2⟩,
    ⟨fun i => (z i).zz.1,fun i => (z i).zz.2.1,fun i => (z i).zz.2.2⟩,
    fun i => (z i).cap,fun i => (z i).log,p⟩

namespace Kernel
variable (e : Kernel F P₀)
theorem pay_full (slack : 0 < ε)
    (z : ∀ i, Tile ε d (work i).1.1.1 (x₀ i) (x₁ i) (x₂ i) (L₀ i))
    (p : ∀ i, bill (work i).1.1.1 (work i).1.2.1 (work i).2.1 (L₀ i) ≤ cost i) :
    Paid F work (fun i => e.full (work i)) cost := by
  have h := tiles slack z p
  have b := h.budget
  have a := Fixed.var (F:=F) (X:=Work P₀)
  have w := Paid.input (F:=F) (a:=work) (T:=cost)
  have j := Fixed.var (F:=F) (X:=(Work P₀ × ℕ) × ℕ)
  have u := j.fst.fst
  have l := a.fst.fst.fst.snd.snd.snd
  have m := (u.fst.fst.snd.pair ((u.fst.snd.snd.get j.fst.snd).pair j.snd)).seq e.pa
  have n := (u.fst.fst.snd.pair (j.fst.snd.pair (u.snd.snd.get j.snd))).seq e.pb
  have r := w.fst.fst.fst
  exact h.multiply r.fst w.fst.snd.fst r.snd.fst r.snd.snd.fst r.snd.snd.snd w.snd.fst
    (a.fst.snd.fst.payRect l m work b h.areas.2.1)
    (l.payRect a.snd.fst n work b h.areas.2.2)

theorem quick_make :
    Quick F (fun x : (Work P₀ × Grid F) × ℕ => x.1.1.1.2.1)
      (fun x => e.make x.1 x.2) := by
  have w := Fixed.var (F:=F) (X:=((Work P₀ × Grid F) × ℕ) × ℕ)
  have u := w.fst.fst.fst
  exact quick_run Fixed.var.fst.fst.fst.snd.fst (u.fst.snd.snd.get w.snd)
    ((u.fst.fst.snd.pair ((u.fst.snd.snd.get w.snd).pair
      ((u.snd.snd.get w.fst.snd).pair ((w.fst.fst.snd.get w.snd).get w.fst.snd)))).seq e.pc)

theorem pay_all (slack : 0 < ε)
    (z : ∀ i, Tile ε d (work i).1.1.1 (x₀ i) (x₁ i) (x₂ i) (L₀ i))
    (p : ∀ i, bill (work i).1.1.1 (work i).1.2.1 (work i).2.1 (L₀ i) ≤ cost i) :
    Paid F work (fun i => e.all (work i)) cost := by
  have h := tiles slack z p
  have b := h.budget
  let v := fun i => (work i,e.full (work i))
  have u : Paid F work v cost := Paid.input.pair (e.pay_full slack z p)
  refine u.seq ?_
  let S := fun i => ((work i).1.2.1:ℝ)+1
  let n := fun i => (work i).2.1
  have a : Budget S := fun i => le_add_of_nonneg_left (Nat.cast_nonneg _)
  have t (i) : (n i:ℝ)*S i ≤ (2:ℕ)*cost i := by
    obtain ⟨_,m,y⟩ := h.areas.1 i
    unfold n S
    push_cast
    rw [mul_add,mul_one,mul_comm]
    linarith
  exact Paid.tabulate (f:=fun i => e.make (v i)) b a 2 t
    Paid.input.fst.snd.fst (fixed_empty.paid _ b)
    (Paid.pull e.quick_make (fun j : NR53.Tick n => (v j.1,j.2.val)))

end Kernel

end Batch
end NR15.WP
