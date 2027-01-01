import FastLDMI.Armed.Regroup

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {G H : Charge V K} {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}

def someOnly (J : Finset V) (E : Finset V) := (E ∩ J).Nonempty ∧ ¬ J ⊆ E
def extra (J : Finset V) (t : ℕ) (E : Finset V) : ℤ := by
  classical
  exact if someOnly J E then t else 0

structure Rule (C J : Finset V) (t : ℕ) (G : Charge V K) : Prop where
  lower : ∀ E ⊆ C, ∀ h f, 0 ≤ G E h f
  upper : ∀ E ⊆ C, ∀ h f, G E h f ≤ extra J t E
  mono : ∀ E ⊆ C, ∀ h f g, (∀ i ∈ E, g i ≠ 0 → f i ≠ 0) → G E h g ≤ G E h f

theorem extra_nonneg (J : Finset V) (t : ℕ) (E : Finset V) : 0 ≤ extra J t E := by
  unfold extra; split <;> omega

theorem extra_zero (t : ℕ) (g : J ⊆ C) : extra J t C = 0 :=
  if_neg (fun h => h.2 g)

variable [DecidableEq K]

theorem rule_proper (t : ℕ) (C D : Finset V) (K : Type) [Field K] [DecidableEq K] :
    Rule (K:=K) C (C ∩ D) t (proper t (C ∩ D) D) := by
  constructor
  · intro E _ h f; unfold proper; split; exact (tax_lim ..).1; exact le_rfl
  · intro E p h f
    have w : E ∩ (C ∩ D) = E ∩ D := by rw [← inter_assoc,inter_eq_left.mpr p]
    unfold proper extra someOnly
    simp only [w]
    split; exact (tax_lim ..).2.1; exact le_rfl
  intro E p h f g u
  unfold proper
  split
  · have a : ink E g ⊆ ink E f := by
      intro i v
      obtain ⟨a,d⟩ := mem_filter.mp v
      exact mem_filter.mpr ⟨a,u _ a d⟩
    exact Int.ofNat_le.mpr (min_le_min le_rfl (card_le_card a))
  exact le_rfl

omit [DecidableEq K] in
theorem prune (z : Rule C J t G) (x : Store V K) :
    total G C (Prune.trim univ x) ≤ total G C x := by
  unfold total; dsimp only [Prune.trim]
  apply sum_le_sum
  intro i g
  rw [Prune.record,if_pos (mem_univ _)]
  cases d : x.nodes i with
  | point | pair => exact le_rfl
  | fork l f b a =>
    simp only [tally]
    apply add_le_add_left
    apply z.mono _ (smaller ..)
    intro j p k
    rw [Prune.formula d (mem_part.mp p).2] at k
    split at k
    · exact k
    contradiction

omit [DecidableEq K] in
theorem prolong (z : Rule C J t G) (p : D ⊆ C) (h : V)
    (R : Matrix V V K) (g : V → K) (u : ℤ) (τ : Twig V K) :
    tally G D h (Grove.prolong R g u τ) ≤ tally G D h τ + extra J t D := by
  have e := extra_nonneg J t D
  cases τ with
  | point | pair => simpa [tally,Grove.prolong] using e
  | fork l f b a =>
    have := z.lower D p h f
    have := z.upper D p h g
    rw [Grove.prolong,tally,tally]; omega

theorem shorten (G : Charge V K) (C : Finset V) (h : V) (τ : Twig V K) (u : ℤ) :
    tally G C h (shorter u τ) = tally G C h τ := by
  cases τ <;> rfl


end
end FastLDMI.Armed
