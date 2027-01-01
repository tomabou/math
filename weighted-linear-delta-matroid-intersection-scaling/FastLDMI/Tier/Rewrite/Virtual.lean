import FastLDMI.Tier.Rewrite.Leaf
import FastLDMI.Tier.Batch.Result

/-! # A deferred branch absorbs its chosen arm and the contact at its boundary -/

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

open Traverse
variable {d : Axis V} {z : Traverse.State V K} {θ : V → V}
  {H₀ : Matrix V V K} {O : Polar.Change V K}
  {G : Batch.Deck V K}

variable [DecidableEq K]

def interim (M : Polar.Change V K) (D : Finset V) := turn K D * M

theorem interim_eq (M : Polar.Change V K) (D : Finset V) (s : Span C a) :
    block a (interim M D) = turn K (pull a D) * block a M := by
  rw [interim,Sectional.block_mul s (split_turn _ _),sub_turn s]

theorem switch (M : Polar.Change V K) (t : ∀ i, C i → (i ∈ D ↔ i ∈ pattern b h)) :
    Switch C h b M (interim M D) := by
  intro U _ _ a s j k p q
  rw [interim_eq _ _ s,same_pull s t]
  have f : pull a (pattern b h) = pattern k j := by
    ext i; rw [mem_pull,sub_pattern s p q]
  rw [f]

theorem absorbing (g : Boundary S C P q p M N 0 B D)
    (n : ∀ i, C i → i ∉ S.pick) :
    ActContact C (interim M D) N B := by
  intro U _ _ a s
  rw [g.map s,empty_pull s n,one_turn,Matrix.mul_one,interim_eq _ _ s]
  have z : (0 : Matrix V V K).submatrix a a = 0 := rfl
  rw [z,neg_zero,slide_zero,Matrix.mul_one,Matrix.mul_assoc]

def credit (q : V → ℤ) (D : Finset V) (P : Book V K) :=
  fun i => P.offset i + if i ∈ D then q i else 0

theorem update (g : Boundary S C P q p M N 0 B D) (v : C b)
    (t : ∀ i, C i → (i ∈ D ↔ i ∈ pattern b h))
    (n : ∀ i, C i → i ∉ S.pick) (l : ∀ i, C i → ¬S.book.visible i) :
    Update C h b P (S.updated (credit q D P)) q p := by
  refine ⟨v,g.mate,?_,l,?_,?_⟩
  · intro i c
    simp [Selection.updated,flipPrice,n i c,g.pay i c]
  · intro i c
    simp [Selection.updated,credit,openedFee,t i c]
  intro i c
  simp [g.price i c,flipPrice,t i c]

theorem deferred (d : Axis V) (g : Boundary S (G.part h) P G.q p M N 0 G.H D)
    (v : G.part h (G.next h))
    (t : ∀ i, G.part h i → (i ∈ D ↔ i ∈ pattern (G.next h) h))
    (n : ∀ i, G.part h i → i ∉ S.pick) (a : ∀ i, G.part h i → ¬S.book.visible i)
    (r : h ∈ G.roots) (w : G.nodes h = .fork l f x c)
    (e : Stored P (G.bins h) (G.part h) h G.q M (G.nodes h)) :
    Back S (G.part h) P G.q (Batch.rollup d G).val.1 (G.next h) p N
      ((Batch.rollup d G).val.2 (G.next h)) := by
  refine ⟨credit G.q D P,?_,Balanced.by_point ?_,
    Batch.rollup_stored d r w e (update g v t n a) (switch M t)
      g.legal (absorbing g n)⟩
  · intro i b
    exact iff_of_false (n _ b) (n _ (by rw [g.mate i b]; exact e.face.mate i b))
  intro i b
  simp only [tally,credit,Selection.bill,if_neg (n i b),g.price i b,flipPrice]
  split_ifs <;> omega

end
end FastLDMI.Tier.Rewrite
