import FastLDMI.Tier.Focus.Issue

/-! # Frequency and aggregate dimensions of the emitted large jobs -/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Focus
open Polar Arbor Unroll Inventory Pulse Traverse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}
  {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Traverse.Entry V K}
  {u : Store V K} {es : List (Traverse.Entry V K)}

open Stream Material MM MM.Schur Polar.Frontier TimeSplit Sweep
variable {m n k H : ℕ} {e : V ≃ Fin m} {w : Fin n}
  {G : Sq K (m+n)} {xs ys : Material.Program K (m+n)}
  {F : Jobs V K k} {i₀ j₀ : Fin k}
  {ε C : ℝ} {d : Bank} {u₀ M₀ : ℕ} {R : Matrix V V K}

structure UpperBound (t : Policy) (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k)
    (j : ℕ) (xs : Queue K m k) : Prop where
  regular : ∀ i ∈ xs, i.Regular
  width : Material.width xs ≤ j + breadth xs
  breadth : Material.breadth xs ≤ 4*∑ i ∈ Stream.setOf k j, (F i).charge.1
  length : xs.length ≤ (∑ i ∈ Stream.setOf k j, (F i).charge.2)+
    (∑ i ∈ Stream.setOf k j, pairs r (F i))+6*j
  active : ∀ a, frequency xs a =
    ∑ i ∈ Stream.setOf k j, if big t (F i) then flagged (area (k+k) e (F i) a) else 0

theorem upper_shape (t : Policy) (r : Axis V) (e : V ≃ Fin m) (a : ∀ i, Good (F i))
    (d : ∀ i, Packed e (F i)) (j : ℕ) (h : j ≤ k) :
    UpperBound t r e F j (upper t r e F j h) := by
  induction j with
  | zero =>
    constructor <;> simp [upper,frequency,Material.width,breadth,set_zero]
  | succ j ih =>
    let i : Fin k := ⟨j,h⟩
    obtain ⟨u,v,p,q,w⟩ := ih (Nat.le_of_succ_le h)
    have z : Shape r e (F i) (slice r e F i) := tick_shape r e (a i) (d i) _ _
    rw [upper]
    by_cases g : big t (F i)
    · rw [if_pos g]
      constructor
      · intro f g
        exact (List.mem_append.mp g).elim (z.regular f) (u f)
      · rw [width_append,breadth_append,z.width]; dsimp only [i]; omega
      · rw [breadth_append,sum_step _ i]
        have t := z.broad
        change Material.breadth (slice r e F i) + _ ≤ _
        dsimp only [i] at t ⊢
        omega
      · rw [List.length_append,sum_step _ i,sum_step _ i]
        have t := z.length
        change (slice r e F i).length + _ ≤ _
        dsimp only [i] at t ⊢
        omega
      intro b
      rw [frequency_append,z.active,w,sum_step _ i,if_pos g]
    rw [if_neg g,List.nil_append]
    refine ⟨u,by omega,?_,?_,?_⟩
    · rw [sum_step _ i]
      dsimp only [i]; omega
    · rw [sum_step _ i,sum_step _ i]
      dsimp only [i]; omega
    intro b
    rw [w,sum_step _ i,if_neg g,zero_add]


end
end FastLDMI.Tier.Focus
