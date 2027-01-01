import FastLDMI.Arms.TJ.Cull.Shape

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I} {m : ℕ} {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}

theorem outside (v : Direct M) (p : Thin M A (trial M X t j k) (M j) L J P)
    (φ : I → I) (s : Finset I) :
    ∃ z, Model M A φ P X j j (range A φ s t (s ∪ t) L J) z := by
  let a := (X.mask t).r k / (M j).r k
  obtain ⟨z,m⟩ := finish (α:=a) (X:=X) p v (by
    simp [trial,Symbol.diff,Term.size,Symbol.mask,v _,negB,a];omega)
    (fun ρ => by
      simp only [trial,Symbol.diff,Term.val,v j,one_mul,neg_mul,Symbol.mask,a]
      rw [←sub_eq_add_neg,sub_eq_zero]) φ
  exact ⟨z,m.enlarge subset_union_right⟩

theorem tagged {w : Finset I} (h : i ∈ L) (u : i ∉ A) (g : J ⊆ L.erase i)
    (q : ∃ z, Model M A φ P X j b (range A φ s t w (L.erase i) J) z)
    (v : Direct M) (Y : Symbol I K) :
    ∃ z, Model M A φ (.fork (.add i (.lift A Y (.say (M i).e))) P)
      X j b (range A φ s t w L J) z := by
  obtain ⟨z,p⟩ := q
  obtain ⟨a,r⟩ := range_tap (φ:=φ) (s:=s) (t:=t) (w:=w) h u g
  exact ⟨_,(p.tap v u a Y).enlarge r⟩

set_option maxHeartbeats 1100000 in
theorem model (v : Direct M) (u : Duel M A φ L s i X t j J w b P)
    (m : Matchup (view M 0) A L φ s i (X.atRow 0) t j) :
    ∃ z, Model M A φ P X j b (range A φ s t w L J) z := by
  induction u with
  | @dark L s i x t j J P _ p =>
    obtain ⟨z,m⟩ := finish (α:=0) (X:=x) p v (if_pos rfl)
      (fun ρ => by simp [Symbol.mask]) φ
    exact ⟨z,m.enlarge subset_union_right⟩
  | leaf _ l =>
    apply dense v
    rcases m.early.reach with h|⟨k,h,z⟩
    · exact h
    exact (z (l _ (m.paint.sub h)).2).elim
  | outside _ _ _ _ p => exact outside v p _ _
  | omitZero _ l _ n q ih =>
    have z := (m.shrink l n).1
    exact tagged l.1 n (q.endpoints z).1.sub (ih z) v _
  | omitTemp _ l _ _ n q ih =>
    have z := (m.shrink l n).1
    exact tagged l.1 n (q.endpoints z).1.sub (ih z) v _
  | @pair L s i x t j k g a h b R w c P J U z Q _ l y n o u r ih kh =>
    have f := m.paint.root (m.paint.fixed _ n)
    have e := m.first_away l n
    obtain ⟨p₁,p⟩ := ih (o.matchup m.paint f m.early e)
    obtain ⟨q,r₁,r₂⟩ := (o.restore m.paint f m.early e (u.safe 0)).silence P.silent_zero
    have b₁ := (m.trim q.sub r₁).after_zero (l.trim q.sub (r₁ n)) n r₂
    obtain ⟨p₂,p'⟩ := kh b₁
    obtain ⟨d,e₁,e₂⟩ := r.endpoints b₁
    have a₁ := pair_sum (m.trim (q.trans d).sub e₁) (l.trim (q.trans d).sub (e₁ n)) n
      (r₂.trim d.sub) e₂
    apply pair_model v n y o p p'
    unfold range
    rw [o.fresh_eq]
    exact a₁.expand q.sub d.sub e₁ (mem_roots.mp (m.paint.fixed _ n)).1
  | @temp L s i x t j k R w c P J U z Q _ l y a n u r ih kh =>
    have f := m.first_temp l n y a
    obtain ⟨p₁,p⟩ := ih f
    obtain ⟨q,r₁,r₂⟩ := u.endpoints f
    have b₁ := (m.trim q.sub r₁).after_temp (l.trim q.sub (r₁ n)) n y r₂
    obtain ⟨p₂,p'⟩ := kh b₁
    obtain ⟨d,e₁,e₂⟩ := r.endpoints b₁
    have a₁ := temp_sum (m.trim (q.trans d).sub e₁) (l.trim (q.trans d).sub (e₁ n)) n
      y (r₂.trim d.sub) e₂
    exact temp_model v n y p p' (a₁.expand q.sub d.sub e₁ (mem_roots.mp (m.paint.fixed _ n)).1)

end Cull

end
end FastLDMI.Arms.TJ
