import FastLDMI.Tier.Rewrite.Lift

/-! # Applying a change of coordinates and the physical twist on restricted blocks -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {h i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

variable {g : V → V}

def convert (A M : Polar.Change V K) (D : Finset V) := A * M * turn K D

theorem part_block (s : Span C a) (u : Grouped g A) (v : Sectional.Closed g C) (M : Polar.Change V K)
    (D : Finset V) :
    block a (convert A M D) = block a A * block a M * turn K (pull a D) := by
  have t : Borderless (C ∘ slot) (turn K D) :=
    fun _ _ n => v (Grouped.turn g D n)
  rw [convert,block_right t s,Sectional.block_mul s (u.split v),sub_turn s]

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Field K] in
theorem block_at (t : block a M = block a N) (i j : H U) :
    M (both a i) (both a j) = N (both a i) (both a j) :=
  congrArg (fun y => y i j) t

omit [Field K] in
theorem block_same
    (p : ∀ {U : Type} [Fintype U] [DecidableEq U] {a : U → V},
      Span C a → block a M = block a N) :
    ∀ i j, C (slot i) → C (slot j) → M i j = N i j := by
  classical
  intro i j u v
  obtain ⟨i,rfl⟩ := (both_span (Span.subtype C)).fill i u
  obtain ⟨j,rfl⟩ := (both_span (Span.subtype C)).fill j v
  exact block_at (p (Span.subtype C)) i j

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
theorem grouped_block (u : Grouped g A) (a : U → V) : Grouped (g ∘ a) (block a A) := by
  intro i j n
  simpa only [Function.comp_apply,spot] using (u (i:=both a i) (j:=both a j) n)

theorem convert_block (w : Sheet P C x M) (u : Grouped g A) (v : Sectional.Closed g C)
    (a : ∀ i, C i → x.m i = g i)
    (D : Finset V) :
    ∀ i j, C (slot i) → C (slot j) → convert A M D i j ≠ 0 → x.m (slot i) = x.m (slot j) := by
  classical
  let s := Span.subtype C
  have e : Grouped (x.m ∘ Subtype.val) (block (Subtype.val : Subtype C → V) M) := by
    intro i j n
    simpa only [Function.comp_apply,spot] using
      w.block _ _ ((both_span s).mem i) ((both_span s).mem j) n
  have f : x.m ∘ (Subtype.val : Subtype C → V) = g ∘ Subtype.val := funext fun i => a _ i.property
  rw [f] at e
  have b := ((grouped_block u (Subtype.val : Subtype C → V)).mul e).mul
    (Grouped.turn _ (pull Subtype.val D))
  rw [←part_block s u v] at b
  intro i j p q n
  rw [a _ p,a _ q]
  obtain ⟨i,rfl⟩ := (both_span s).fill i p
  obtain ⟨j,rfl⟩ := (both_span s).fill j q
  simpa only [Function.comp_apply,spot] using (b (i:=i) (j:=j) n)


end
end FastLDMI.Tier.Rewrite
