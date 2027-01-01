import FastLDMI.Shade.Spine

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Shade
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}
open Unroll
variable {s v w : List (Stamp V K)} {c : Stamp V K} {r r' : List (Event V K)}
  {X Y Z₁ : Stripe V K} {o : Event V K} {φ : Finset V → Bool}

theorem visit_inside (s : i ∈ C) (r : c ∈ visit D i C h τ) :
    i ∈ c.scope ∧ c.scope ⊆ C := by
  induction τ generalizing C h c with
  | pair | point => simp [visit] at r
  | fork l f b a ih =>
    have z : i ∈ part C b.m (b.m i) := mem_part.mpr ⟨s,rfl⟩
    have w : ∀ c ∈ visit D i (part C b.m (b.m i)) (b.m i) (a (b.m i)),
        i ∈ c.scope ∧ c.scope ⊆ C := by
      intro c' k
      have d := ih _ z k
      exact ⟨d.1,d.2.trans (smaller ..)⟩
    rw [visit,put] at r
    split at r
    · rcases List.mem_cons.mp r with rfl|t
      · exact ⟨s,Subset.refl _⟩
      exact w _ t
    exact w _ r

theorem spine_inside (r : c ∈ spine D i X) : i ∈ c.scope ∧ c.scope ⊆ band X i :=
  visit_inside (in_band.mpr rfl) r

theorem ordered (a : Extracted P J X L r Y M) (D : Finset V) (i : V) :
    Ordered i (spine D i Y) := by
  refine ⟨?_,fun _ p => (spine_inside p).1⟩
  induction a with
  | nil _ g => rw [visit_nil g]; simp
  | @snoc r W B Y M o w g ih =>
    by_cases k : i ∈ o.scope
    · rw [visit_in g _ k,put]
      split
      · rw [List.pairwise_cons]
        exact ⟨fun _ h => Finset.ssubset_of_subset_of_ssubset (spine_inside h).2 (step_sub g k),ih⟩
      exact ih
    rwa [visit_out g _ k]

theorem localize (d : Forest P (inside C) x L) (D : Finset V) (k : i ∈ C) :
    spine D i (stripe (expand C x)) = travel D C i x := by
  have m : band (stripe (expand C x)) i = part C x.m (x.m i) := by
    ext j
    rw [in_band,mem_part]
    simp only [stripe,expand,pad,if_pos k]
    by_cases y : j ∈ C
    · simp [y]
    have n : j ≠ x.m i := fun b => y (b.symm ▸ d.internal k)
    simp [y,n]
  rw [spine,m,travel]
  simp only [stripe,expand,pad,if_pos k,if_pos (show x.m i ∈ C from d.internal k)]


end
end FastLDMI.Shade
