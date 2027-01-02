import NR15.Load.Sheet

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

variable {input : I → X} {sl : Span}

variable {s₀ : Slip F P₀} {src : I → Slip F P₀}
  {fee x' y' z' : ℝ}


structure Plan (ε : ℝ) (d B : ℕ) (dims : Dims) (cfg : Params) (fee ρ : ℝ) : Prop where
  slack : 0 < ε
  base : (B:ℝ) ≤ fee
  positive : 0 ≤ ρ
  tiles : ∃ x y z W, Tile ε d dims x y z W ∧
    ∀ β m, bill dims (width cfg β) m W ≤ fee + (m:ℝ)*(delay cfg β*ρ)

namespace Kernel
variable (e : Kernel F P₀)

def print (d : ℕ) (ε : ℝ) : Print (Marks (Driver P₀)) (Msg F) (Msg F) :=
  fun v out t => e.printed v = out ∧ (v.1.1:ℝ) ≤ t ∧ ∃ x y z W,
    Tile ε d v.1.2.2.1.1 x y z W ∧ ∀ β,
      bill v.1.2.2.1.1 (width v.1.2.1 β) (listAt v β).1 W ≤ t

theorem issue (d : ℕ) (z : 0 < ε) : Bill F (e.print d ε) := by
  apply Bill.uniform
  intro I a b T h
  choose x y t W u v using fun i => (h i).2.2
  exact (e.print_pay z u v (fun i => (h i).2.1)).congr fun i => (h i).1

theorem prints (p : Plan ε d B driver.1 cfg fee ρ)
    (u : l₀.length = B) (t : fee + load (rate cfg ρ) l₀ ≤ W) (bits : Mem Bool) :
    ∃ out, Shows out (l₀.map (render (e.loader driver cfg))) ∧
      ∀ buf, Shows buf l₀ → e.print d ε ((B,cfg,driver,bits),buf) out W := by
  obtain ⟨x,y,z,w,h,v⟩ := p.tiles
  let f := render (e.loader driver cfg)
  let out := tab (WP.blank F) B fun i => f (l₀[i]?.getD (WP.blank F))
  refine ⟨out,?_,?_⟩
  · intro i hi
    have l : i < l₀.length := by simpa using hi
    dsimp only [out];rw [tab_in _ _ (by omega),List.getElem_map]
    simp [l,f]
  intro buf r
  have a (β) : bill driver.1 (width cfg β) (pick β buf B).1 w ≤ W := by
    refine (v β _).trans ((add_le_add_right ?_ _).trans t)
    rw [← u]
    exact count_le p.positive r β
  have b := count_le (cfg:=cfg) p.positive r true
  have l : 0 ≤ load (rate cfg ρ) l₀ :=
    le_trans (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) p.positive)) b
  refine ⟨?_,p.base.trans ((le_add_of_nonneg_right l).trans t),x,y,z,w,h,a⟩
  funext i
  by_cases h₁ : i < B
  · have j : i < l₀.length := by omega
    simp [printed,out,tab_in _ _ h₁,r _ j,j,f]
  simp only [printed,out,tab_out _ _ (not_lt.mp h₁)]
end Kernel

end Batch
end NR15.WP
