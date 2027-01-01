import FastLDMI.Tier.Surface.Proof
import FastLDMI.Tier.Track.Eligible

/-! # Count only those off-hub entries that lie in the two-price interval -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Dues
open Surface Sectional Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}
  {Y₀ Y₁ Y₂ P Q L₀ L₁ E₀ : Sq K m}
  {v : Visible.Inputs K m k} {c : Fin m → Prop} {J : Matrix (Fin m) (Fin m) (Option K)}
  {w₀ : Reform.Archive K k m} {u₀ M₀ N₀ : ℕ} {C₀ B₀ S₀ T₀ ε : ℝ}
  {g₀ : MM.Kernels} {d₀ : MM.Bank}


omit [Field K] in
theorem touches (a : live t e D F α) :
    (F α).item.scope.card < t.threshold ∧ (pull e D ∩ (F α).item.scope).Nonempty := by
  obtain ⟨i,b,c⟩ := a.2
  exact ⟨lt_of_not_ge a.1, i, mem_inter.mpr ⟨(mem_pull ..).mpr c,b⟩⟩

omit [Field K] in
theorem count (a : live t e D F α) (q : V → ℤ) (h : V) (l : ℤ) :
    Track.occur (pull e D) t.threshold (F α).item.scope q h l =
    ((F α).item.scope.filter fun i => q h ≤ q i ∧ q i ≤ q h + 2*l).card := by
  rw [Track.occur,if_pos (touches a)]
  simp [Track.incidence,← sum_filter]

variable [DecidableEq K]

theorem width {s : Fin n → K} (g : V → Fin n)
    (a : live t e D F α) (q : V → ℤ) (h : V) (l : ℤ)
    (u : ∀ j, s j ≠ 0 → ∃ i ∈ (F α).item.scope, g i = j ∧ q h ≤ q i ∧ q i ≤ q h + 2*l) :
    Rectangular.weight s ≤ Track.occur (pull e D) t.threshold (F α).item.scope q h l := by
  rw [count a q h l]
  apply le_trans _ (card_image_le (f:=g))
  apply card_le_card
  intro j b
  obtain ⟨i,x,rfl,y⟩ := u j (mem_filter.mp b).2
  exact mem_image_of_mem _ (mem_filter.mpr ⟨x,y⟩)

theorem spread_width (n : ℕ) (b : Regular t F) (w : Thin z) (a : live t e D F α) :
    Rectangular.weight (Stream.spread n e (F α)) ≤ Track.eligible z (pull e D) α := by
  apply width (fun i => Fin.castAdd n (e i)) a
  intro j v
  obtain ⟨i,p,rfl⟩ := (Small.mem ..).mp (Small.spread_mem e (b.good α) v)
  have s : Stream.base e (F α) (e i) ≠ 0 := by
    have r : Stream.ray e (F α) (e i) ≠ 0 := by
      simpa [Stream.spread] using v
    have g : e (F α).origin ≠ e i := by
      intro k
      rw [← k] at r
      exact r (row_zero ((z.step _).ready e).unit)
    rwa [Stream.ray,row_away g] at r
  have h := ((z.step α).ready e).downward (e i) s
  simp only [Stream.base,Function.comp_apply,Equiv.symm_apply_apply,b.origin α a.1] at h s
  exact ⟨i,p,rfl,h,w α a.1 i p s⟩

end
end FastLDMI.Tier.Dues
