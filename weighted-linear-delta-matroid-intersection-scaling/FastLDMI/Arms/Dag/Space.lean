import FastLDMI.Arms.Dag.Fresh

/-! # Linear size and sharp report count of one comparison -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {s t w r A L J R g h : Finset I} {i j k a b c : I} {φ : I → I}
    {M : I → Symbol I K} {x y z : Symbol I K} {ρ : I → K}
    {P Q : Script I K}

def Budget (A : Finset I) (φ : I → I) (L s t : Finset I) (x : Symbol I K)
    (J w : Finset I) (P : Script I K) :=
  P.count + J.card ≤ (fresh A φ s t w).card + L.card + 1 ∧
  P.size + 16*J.card ≤ x.e.size + 16*((fresh A φ s t w).card+L.card) + 8

omit [Fintype I] [Field K] in
theorem Budget.retire (k : I) (n : k ∈ L)
    (v : Budget A φ (L.erase k) s t x J w P) (d : Direct M) (y : Symbol I K) :
    Budget A φ L s t x J w (.fork (.add k (.lift A y (.say (M k).e))) P) := by
  unfold Budget at v ⊢
  rw [card_erase_of_mem n] at v
  have := card_pos.mpr (show L.Nonempty from ⟨_,n⟩)
  simp only [Script.count,Script.size,d k,Term.size]
  omega

omit [Fintype I] in
theorem Thin.subset (q : Thin M A x y L J P) : J ⊆ L := by
  induction q with
  | done => exact Subset.rfl
  | step _ _ ih => exact ih.trans (erase_subset _ _)

set_option maxHeartbeats 1000000 in
theorem Duel.space (v : Duel M A φ L s i x t j J w b P) (d : Direct M)
    (m : Matchup (view M 0) A L φ s i (x.atRow 0) t j) :
    Budget A φ L s t x J w P := by
  induction v with
  | dark _ v =>
    have y := v.space d
    have h := card_le_card v.subset
    simp only [Symbol.mask] at y
    unfold Budget;omega
  | leaf _ l =>
    simp only [Budget,Script.count,Script.size,Symbol.minor,Term.size,d _];omega
  | outside _ _ _ _ v =>
    have y := v.space d
    have h := card_le_card v.subset
    simp only [trial,Symbol.diff,Symbol.mask,d _,Term.size] at y
    unfold Budget;omega
  | omitZero _ l _ n _ ih =>
    exact Budget.retire _ l.1 (ih (m.shrink l n).1) d _
  | omitTemp _ l _ _ n _ ih =>
    exact Budget.retire _ l.1 (ih (m.shrink l n).1) d _
  | @pair L s i x t j k g a h b R w c P J U z Q _ l y n u v r ih kh =>
    have f := m.paint.root (m.paint.fixed _ n)
    have e := m.first_away l n
    have p := ih (u.matchup m.paint f m.early e)
    obtain ⟨q,r₁,r₂⟩ := (u.restore m.paint f m.early e (v.safe 0)).silence P.silent_zero
    have b₁ := (m.trim q.sub r₁).after_zero (l.trim q.sub (r₁ n)) n r₂
    have g₁ := kh b₁
    obtain ⟨o,e₁,e₂⟩ := r.endpoints b₁
    have d₁ := q.trans o
    have a₁ := (m.trim d₁.sub e₁).fresh_pair (l.trim d₁.sub (e₁ n)) n (r₂.trim o.sub) e₂
    unfold Budget at p g₁ ⊢
    rw [u.fresh_eq,d a,Term.size] at p
    simp only [firstPart,Script.size,Script.count]
    omega
  | @temp L s i x t j k R w c P J U z Q _ l y a n v r ih kh =>
    have f := m.first_temp l n y a
    have p := ih f
    obtain ⟨q,r₁,r₂⟩ := v.endpoints f
    have b₁ := (m.trim q.sub r₁).after_temp (l.trim q.sub (r₁ n)) n y r₂
    have g₁ := kh b₁
    obtain ⟨o,e₁,e₂⟩ := r.endpoints b₁
    have d₁ := q.trans o
    have a₁ := (m.trim d₁.sub e₁).fresh_temp (l.trim d₁.sub (e₁ n)) n y (r₂.trim o.sub) e₂
    unfold Budget at p g₁ ⊢
    simp only [trial,Symbol.diff,Symbol.mask,d _,Term.size] at p
    rw [d j,Term.size] at g₁
    simp only [firstPart,Script.size,Script.count]
    omega

end FastLDMI.Arms.Dag
