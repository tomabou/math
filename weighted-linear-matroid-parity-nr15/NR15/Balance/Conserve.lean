import NR15.Balance.Append

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}


theorem pair_match {x' y' : Col F} (v : ∀ i ∈ P, i ∈ V ↔ i ∈ W)
    (c₀ : ∀ j ∈ P ∩ V, ∀ i ∈ P, A j i = B j i)
    (e : ∀ i ∈ P, x i = x' i) (f₁ : ∀ i ∈ P, y i = y' i) :
    Pair V A x y P → Pair W B x' y' P := by
  intro z
  have a₁ : P \ W = P \ V := by
    ext i;rw [mem_sdiff,mem_sdiff]
    exact and_congr_right fun h => not_congr (v _ h).symm
  refine ⟨a₁.symm ▸ z.two,fun q h s₁ s₂ => z.inject q ?_ ?_ ?_⟩
  · intro j r
    obtain ⟨l,g⟩ := mem_inter.mp r
    exact (read_congr (fun i _ => rfl) (c₀ j r)).trans (h _ (mem_inter.mpr ⟨l,(v _ l).mp g⟩))
  · exact (read_congr (fun i _ => rfl) e).trans s₁
  exact (read_congr (fun i _ => rfl) f₁).trans s₂

theorem same_task {t' : Tape}
    (v : P ⊆ rows b) (w₁ : P ⊆ rows c) (cut : sources b = sources c)
    (g : ∀ j ∈ cols b, j ∈ P → ∀ i ∈ P, axis b D j i = axis c D' j i)
    (e : ∀ k i, i ∈ P → endpoint b D t k i = endpoint c D' t' k i)
    (tr : trial t j = trial t' j) : task b D t j P ↔ task c D' t' j P := by
  have f₁ : ∀ i ∈ P, i ∈ cols b ↔ i ∈ cols c := fun _ r => by
    rw [col,col,cut,and_iff_right (v r),and_iff_right (w₁ r)]
  unfold task leftOf rightOf
  rw [tr]
  refine ⟨pair_match f₁ (fun i a₁ => g _ (mem_inter.mp a₁).2 (mem_inter.mp a₁).1)
    (e _) (e _),pair_match (fun _ s₁ => (f₁ _ s₁).symm) ?_ (fun i h => (e _ i h).symm)
      (fun i h => (e _ i h).symm)⟩
  intro i r k u
  obtain ⟨l,z⟩ := mem_inter.mp r
  exact (g _ ((f₁ i l).mpr z) l _ u).symm

def Equivalent (b : Board) (D : Factors F) (t : Tape)
    (c : Board) (D' : Factors F) (t' : Tape) (i : ℕ) :=
  ∀ P, P ⊆ rows b ∧ task b D t i P ↔ P ⊆ rows c ∧ task c D' t' i P

namespace Equivalent
variable {t' : Tape}
theorem deny (g : Equivalent b D t c D' t' i) (h : denied b D t i) : denied c D' t' i := by
  intro U s₁ v₁
  obtain ⟨q,w₁⟩ := (g U).mpr ⟨s₁,v₁⟩
  exact h U q w₁
theorem best (g : Equivalent b D t c D' t' i) (h : Best (rows b) (task b D t i) P) :
    Best (rows c) (task c D' t' i) P := by
  obtain ⟨l,z⟩ := (g P).mp ⟨h.sub,h.ok⟩
  exact ⟨l,z,fun Q p₀ g₁ => let r := (g Q).mpr ⟨p₀,g₁⟩;h.top Q r.1 r.2⟩
end Equivalent


end NR15.Gate
