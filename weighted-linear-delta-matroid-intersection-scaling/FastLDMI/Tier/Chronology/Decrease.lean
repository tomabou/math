import FastLDMI.Tier.Chronology.Partial

/-! # Binary joins consume distinct old classes -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Chronology
open Polar Bundle Arbor Motion Port Sectional Traverse Expose WeakPrice Balance
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {r t : Balance.Moment V} {j₀ : Balance.Cut V} {E : List (Balance.Cut V)}
  {σ τ₀ : V → V} {p : V → ℤ} {w : ℕ → Point V K} {G H : Point V K}
  {O : Matrix V V K} {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


variable {b₀ b₁ : Booklet V K}

def count (g : V → V) := (univ.image g).card

theorem count_le (g : V → V) : count g ≤ Fintype.card V :=
  card_image_le.trans (by simp)

theorem count_mono (h : Merges g k) : count k ≤ count g := by
  classical
  obtain ⟨u,r,w⟩ := exists_subset_injOn_image_eq_of_surjOn
    (f:=k) (Set.univ : Set V) (univ.image k) (by
      intro i t;obtain ⟨j,_,rfl⟩ := mem_image.mp t; exact ⟨j,trivial,rfl⟩)
  have v : Set.InjOn g ↑u := fun _ a _ b e => w.1 a b (h e)
  rw [count,← w.2,card_image_of_injOn w.1,←card_image_of_injOn v]
  exact card_le_card (image_mono g (subset_univ _))

theorem decrease (d : τ i ≠ τ h) :
    count (together τ i h) + 1 ≤ count τ := by
  apply Nat.succ_le_of_lt
  refine card_lt_card ⟨?_,?_⟩
  · intro j q
    obtain ⟨r,_,rfl⟩ := mem_image.mp q
    unfold together;split <;> exact mem_image_of_mem _ (mem_univ _)
  intro h
  obtain ⟨r,_,k⟩ := mem_image.mp (h (mem_image_of_mem τ (mem_univ i)))
  unfold together at k;split at k
  · exact d k.symm
  next t => exact t k

theorem seats_count (p : Clean σ τ) : (seats σ).card ≤ count τ := by
  refine card_le_card ?_
  intro i t
  exact mem_image.mpr ⟨i,mem_univ _,p.1 _ (mem_filter.mp t).2⟩

theorem initial_count (p : Tiny.seats σ) (g : V → V) :
    count g ≤ (seats σ).card + (seats σ).card := by
  have s : (univ.filter fun i => σ i ≠ i).card + (seats σ).card = Fintype.card V := by
    rw [seats,add_comm,card_filter_add_card_filter_not,card_univ]
  exact (count_le g).trans (s ▸ Nat.add_le_add_right p _)

theorem binary (τ : V → V) (i h : V) (E : List (Cut V)) (r : Moment V) :
    Binary (⟨h,r⟩::E) r.index τ (together τ i h) := by
  have both (j : V) (u : together τ i h j = τ h) : τ j = τ i ∨ τ j = τ h := by
    unfold together at u
    split at u
    next p => exact .inl p
    exact .inr u
  intro j
  by_cases t : together τ i h j = τ h
  · refine .inr ⟨_,List.mem_cons_self,rfl,t.trans (same_hub ..).symm,?_⟩
    rcases both j t with a|a
    · exact ⟨h,fun k m => (both k (m.trans t)).imp_left (fun z => z.trans a.symm)⟩
    exact ⟨i,fun k m => (both k (m.trans t)).symm.imp_left (fun z => z.trans a.symm)⟩
  have v (k : V) (u : together τ i h k ≠ τ h) : together τ i h k = τ k :=
    if_neg (fun a => u (if_pos a))
  exact .inl fun k p => (v _ (p.symm ▸ t)).symm.trans (p.trans (v _ t))
end
end FastLDMI.Tier.Chronology
