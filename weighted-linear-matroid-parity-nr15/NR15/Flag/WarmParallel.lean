import NR15.Flag.BayEcho
import NR15.Flag.ClockMove
import NR15.Flag.VesselPosition
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Flag.Aux.Pulse
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)


variable {z' : Slot y} {c : Bool}
    (q₀ : root p₀ q) (z₀ : root p₁ z)
    (j₀ : paired p₀ p₁ u σ q z)
include p₀ p₁ g₀ a

theorem Lift.pos_base (z₀ : root p₁ z) (w : under p₁ z z') (v : Lift p₀ p₁ u σ r z') :
    pos p₁ z' < base p₀ p₁ u σ z := by
  obtain ⟨q,⟨h,j⟩,_⟩ := head p₀ r
  have k := exists_pair p₀ p₁ g₀ a j w v
  rw [← equal_length p₀ p₁ g₀ a h z₀ k,← v.time p₀ p₁ g₀ a]
  exact (along_kept p₀ p₁ g₀ a j).mp v.safe

theorem Lift.before_base (z₀ : root p₁ z) (w : Beat p₁ z z' c d)
    (v : Lift p₀ p₁ u σ r z') :
    d < Ridge.time p₁ z (base p₀ p₁ u σ z) := by
  have k := v.pos_base p₀ p₁ g₀ a z₀ w.sub
  have k₀ : Ridge.time p₁ z (pos p₁ z'+1) = finish p₁ z' := w.sub.prefix_time le_rfl
  exact w.after.trans_le (k₀.ge.trans
    ((regular p₁ z).mono k (Meter.base_cap p₀ p₁ u σ z)))

theorem Clock.ahead {t : Slot x → ℕ} (o : Clock p₀ t b) (z₀ : root p₁ z) :
    Vessel.Ahead p₁ z N (move p₀ p₁ u σ b t) (Zone.base N b 0)
      (Ridge.time p₁ z (base p₀ p₁ u σ z)) := by
  intro i h z' d w
  have r : b ≤ move p₀ p₁ u σ b t z' := by
    by_contra! e
    obtain ⟨r,v⟩ := (Clock.lt_iff p₀ p₁ g₀ a o).mp e
    exact h.not_gt (v.before_base p₀ p₁ g₀ a z₀ w)
  apply Nat.mul_le_mul_left
  unfold Zone.ticket
  have := Nat.mul_le_mul_left (Zone.step N) r
  omega

include q₀ z₀ j₀

theorem lifted_time :
    time p₀ q (cut p₀ u q) = Ridge.time p₁ z (base p₀ p₁ u σ z) := by
  rw [← equal_length p₀ p₁ g₀ a q₀ z₀ j₀]
  exact runs_equal p₀ p₁ g₀ a q₀ z₀ j₀ le_rfl

theorem prior_beat (w : Beat p₀ q r c d) (h : d < time p₀ q (cut p₀ u q)) :
    ∃ z', Lift p₀ p₁ u σ r z' ∧ Beat p₁ z z' c d := by
  have k : pos p₀ r < cut p₀ u q := by
    by_contra! e
    have v : time p₀ q (pos p₀ r) = start p₀ r := w.sub.prefix_time (Nat.le_succ _)
    exact h.not_ge (((regular p₀ q).mono e (w.sub.time.trans (Nat.le_succ _))).trans
      (v.le.trans ((Nat.le_add_right _ _).trans w.time.ge)))
  obtain ⟨z',v⟩ := relocate p₀ p₁ g₀ a ((along_kept p₀ p₁ g₀ a w.sub).mpr k)
  have e := (transferred p₀ p₁ g₀ a q₀ z₀ v j₀).mp w.sub
  refine ⟨z',v,e,fun h => ?_,?_⟩
  · have := v.length p₀ p₁
    have := w.openAt h
    omega
  have t₀ : time p₀ q (pos p₀ r) = start p₀ r := w.sub.prefix_time (Nat.le_succ _)
  have t₁ : Ridge.time p₁ z (pos p₁ z') = start p₁ z' := e.prefix_time (Nat.le_succ _)
  rw [w.time,← t₀,← t₁,← v.time p₀ p₁ g₀ a,runs_equal p₀ p₁ g₀ a q₀ z₀ j₀ k.le]

theorem concurrent (h : d < Ridge.time p₁ z (base p₀ p₁ u σ z)) :
    ∃ r z' c, Beat p₀ q r c d ∧ Lift p₀ p₁ u σ r z' ∧ Beat p₁ z z' c d := by
  rw [← lifted_time p₀ p₁ g₀ a q₀ z₀ j₀] at h
  obtain ⟨r,c,w⟩ := exists_beat (p:=p₀) (q:=q)
    (h.trans_le ((regular p₀ q).mono (bound_cut p₀ u q) le_rfl))
  obtain ⟨z',e⟩ := prior_beat p₀ p₁ g₀ a q₀ z₀ j₀ w h
  exact ⟨r,z',c,w,e⟩

end NR15.Flag.Aux.Ridge
