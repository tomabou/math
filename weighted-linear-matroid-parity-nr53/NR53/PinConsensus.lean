import NR53.PinGuide

/-! Two completed walks may discover different original pivots. The three ordered selections have identical candidate indices in each class. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x : Data F} {a : Desk F} {i j : Fin n} {z : MapData F} {k : H}
open scoped Classical

section

theorem bucket_on_key {a b : Mem ℕ} {p q : Mem Bool} {u v t : ℕ}
    (h : ∀ i < t, (p i = true ∧ a i = u) ↔ (q i = true ∧ b i = v)) :
    bucket a p t u = bucket b q t v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have l := ih fun i e => h i (Nat.lt_succ_of_lt e)
    have r := h t (Nat.lt_succ_self t)
    change (if p t then store (bucket a p t) (a t) (t+1) else bucket a p t) u =
      (if q t then store (bucket b q t) (b t) (t+1) else bucket b q t) v
    split_ifs <;> grind [store]

namespace Shows
variable {z₁ z₂ : MapData F} {g₁ g₂ : Guide E} (s₁ : Shows z₁ g₁) (s₂ : Shows z₂ g₂)
  (d₁ : InputOK R z₁.1) (d₂ : InputOK R z₂.1)
include s₁ s₂ d₁ d₂

theorem same_bucket (k : H) (p q : Mem Bool)
    (h : ∀ i : Fin n, p i.val = true ↔ q i.val = true) :
    bucket (markAt z₁) p z₁.1.1.1 (g₁.pin k).val =
      bucket (markAt z₂) q z₂.1.1.1 (g₂.pin k).val := by
  rw [d₁.length,d₂.length]
  apply bucket_on_key
  intro i e
  let j : Fin n := ⟨i,e⟩
  change (p j.val = true ∧ markAt z₁ j.val = _) ↔
    (q j.val = true ∧ markAt z₂ j.val = _)
  rw [h j,s₁.pin j,s₂.pin j,Fin.val_inj,Fin.val_inj,Guide.point,Guide.point,
    g₁.group,g₂.group]

theorem consensus (m : z₁.1.1.2 = z₂.1.1.2) (k : H) :
    votes z₁ (g₁.pin k).val = votes z₂ (g₂.pin k).val := by
  have c := s₁.same_bucket s₂ d₁ d₂ k
  rw [s₁.votes_at d₁,s₂.votes_at d₂,winner,winner,rowVotes,rowVotes,
    hubVotes,hubVotes,allVotes,allVotes]
  rw [c (fitPin z₁ (seenRow z₁)) (fitPin z₂ (seenRow z₂))
      (fun i => by rw [s₁.ballot d₁,s₂.ballot d₂,m]),
    c (atHub z₁) (atHub z₂) (fun i => by rw [s₁.supported_hub d₁,s₂.supported_hub d₂]),
    c (supportedAt z₁) (supportedAt z₂) (fun i => by rw [s₁.supported d₁,s₂.supported d₂])]

theorem same_rep (m : z₁.1.1.2 = z₂.1.1.2) (k : H) (e : E.full k) :
    s₁.rep d₁ k = s₂.rep d₂ k := by
  have l := s₁.consensus s₂ d₁ d₂ m k
  rw [(s₁.rep_spec d₁ k e).1,(s₂.rep_spec d₂ k e).1] at l
  exact Fin.ext (Nat.succ.inj l)

end Shows

end

/-! The complete front data, including unused array positions, no longer depend on the order of discovery. -/
namespace Shows
variable {z₁ z₂ : MapData F} {g₁ g₂ : Guide E} (s₁ : Shows z₁ g₁) (s₂ : Shows z₂ g₂)
  (d₁ : InputOK R z₁.1) (d₂ : InputOK R z₂.1)

include s₁ s₂ d₁ d₂

theorem same_norm (m : z₁.1.1.2 = z₂.1.1.2) (i : Fin n) :
    chosenNorm z₁ (votes z₁) i.val = chosenNorm z₂ (votes z₂) i.val := by
  by_cases e : E.full (R.ofAxis i)
  · rw [s₁.chosen_value d₁ i e,s₂.chosen_value d₂ i e,s₁.same_rep s₂ d₁ d₂ m _ e]
  simp [chosenNorm,s₁.full,s₂.full,e]

theorem same_card (m : z₁.1.1.2 = z₂.1.1.2) (i : Fin n) :
    pinCard z₁ (votes z₁) i.val = pinCard z₂ (votes z₂) i.val := by
  have a : wideAt z₁ i.val = wideAt z₂ i.val :=
    Bool.eq_iff_iff.mpr ((s₁.full i).trans (s₂.full i).symm)
  simp only [pinCard,s₁.pin,s₂.pin,Guide.point,a,s₁.speed,s₂.speed,
    g₁.waits,g₂.waits,s₂.full]
  split
  next e => rw [← s₁.rep_val d₁ _ e,← s₂.rep_val d₂ _ e,s₁.same_rep s₂ d₁ d₂ m _ e]
  · rfl

theorem canonical (m : z₁.1 = z₂.1) : reselect z₁ = reselect z₂ := by
  have l : z₁.1.1.2 = z₂.1.1.2 := by rw [m]
  unfold reselect
  rw [m]
  have c : tab 0 z₂.1.1.1 (chosenNorm z₁ (votes z₁)) =
      tab 0 z₂.1.1.1 (chosenNorm z₂ (votes z₂)) := by
    rw [d₂.length]
    funext i
    by_cases e : i < n
    · rw [tab_in _ _ e,tab_in _ _ e]
      exact s₁.same_norm s₂ d₁ d₂ l ⟨i,e⟩
    · rw [tab_out _ _ (le_of_not_gt e),tab_out _ _ (le_of_not_gt e)]
  have a : tab (zeroCard 0) z₂.1.1.1 (pinCard z₁ (votes z₁)) =
      tab (zeroCard 0) z₂.1.1.1 (pinCard z₂ (votes z₂)) := by
    rw [d₂.length]
    funext i
    by_cases e : i < n
    · rw [tab_in _ _ e,tab_in _ _ e]
      exact s₁.same_card s₂ d₁ d₂ l ⟨i,e⟩
    · rw [tab_out _ _ (le_of_not_gt e),tab_out _ _ (le_of_not_gt e)]
  rw [a,c]

omit s₂ d₂ in
theorem canonical_scan [Fintype H] (v : E.Visible) :
    reselect z₁ = guided z₁.1 := by
  obtain ⟨s,y,h⟩ := sealed_scan d₁ E
  have b : Shows (steer z₁.1) (h.guide v) :=
    ⟨y.marks d₁ h v,y.flags d₁ h v,y.speeds d₁ h v,y.factors d₁ h v⟩
  exact s₁.canonical b d₁ d₁ rfl

end Shows

end NR53.Front
