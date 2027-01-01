import FastLDMI.Global.Tape.Linear

/-! # Congruence of the complete table including dormant rows -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Tape
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Delivery Pulse
noncomputable section

variable {V U W K A B : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [DecidableEq K]
    {v : Axis V} {e : Axis U} {w : Axis W} {s t : Stage U K}
    {l r z : Pack U K} {S : Finset ℕ} {M m a c d β γ R n i : ℕ}
    {T : MM.Seed} {H : List Tag}

def MatrixAction (l : Pack U K) (A : Matrix U U K) :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (X : Matrix U W K), result l X = A * X

theorem action (h : ∀ s ∈ l, Linear s) :
    ∃ A : Matrix U U K, MatrixAction l A := by
  induction l with
  | nil => exact ⟨1,fun _ _ _ X => (Matrix.one_mul _).symm⟩
  | cons t l ih =>
    obtain ⟨B,q⟩ := ih (fun s p => h s (List.mem_cons_of_mem _ p))
    obtain ⟨A,u⟩ := h t List.mem_cons_self
    refine ⟨B*A,?_⟩
    intro W _ _ X
    have c : t.image X = A * X := by
      ext i j
      exact congrFun ((Feed.image_col t X j).trans (u _)) i
    rw [result,c,q,Matrix.mul_assoc]

def congruence (l : Pack U K) (B : Matrix U U K) := (result l (result l B)ᵀ)ᵀ
def table (X : Matrix U V K) (A : Matrix V V K) := X * A * Xᵀ

theorem corresponds (h : ∀ s ∈ l, Linear s) (X : Matrix U V K) (A : Matrix V V K) :
    congruence l (table X A) = table (result l X) A := by
  obtain ⟨B,q⟩ := action h
  unfold congruence table
  rw [q,q,q,transpose_mul,transpose_transpose,transpose_mul B X]
  simp only [Matrix.mul_assoc]

theorem contact (h : ∀ s ∈ l, Linear s) (X : Matrix U V K) (A : Matrix V W K) :
    result l (X * A) = result l X * A := by
  obtain ⟨B,q⟩ := action h
  rw [q,q,Matrix.mul_assoc]

theorem clear {Y : Finset U} {i₀ : U} (h : Confined l Y) (k : scope l ⊆ Y) (b : i₀ ∉ Y) (X : Matrix U W K) (j : W) :
    result l X i₀ j = X i₀ j :=
  absent (fun e => b (k (mem_scope.mpr e))) (fun s u p => b (h s u p)) X

end
end FastLDMI.Global.Tape
