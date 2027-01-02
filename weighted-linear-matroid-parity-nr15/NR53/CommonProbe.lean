import NR53.WidthCap

/-! A numerical width d is permitted precisely when each selected incident edge can pay it and every two-unit augmentation still has nonnegative slack. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Locations
open Finset
variable {F : Type} [Field F] {r p e v : ℕ} {A : Mat F r p}
  {w : Fin p → ℤ} {D : Prices r e} {G : Locations r e v}
  {B J : Selection p} {S T : Selection r} {k : Fin v} {d : ℕ}
  {b f : Fin v → ℕ}

theorem Caps.saturated (c : G.Caps D S d b) (y : ∀ i ∈ G.pick S, d ≤ b i) :
    b = G.width S (fun _ => d) := by
  funext i
  unfold width
  split
  next h => exact le_antisymm (c.valid _) (y i h)
  next h => exact c.selected _ h

theorem Maxima.common_test (lim : G.Maxima A w D B S f) (g : G.Fits D)
    (a : Feasible A w D B S) (c : G.Caps D S d b) :
    (∀ i ∈ G.pick S, d ≤ f i) ↔
      (∀ i ∈ G.pick S, d ≤ b i) ∧
      ¬ ∃ K T, Augment A B S K T ∧ slack w (G.move D b) B S K T < 0 := by
  constructor
  · intro h
    have t : ∀ i ∈ G.pick S, d ≤ b i :=
      fun i p => c.best i p _ le_rfl (((lim i p).room.mono (h i p)).1)
    refine ⟨t,?_⟩
    rw [c.saturated t]
    have u := (lim.apply (u:=fun _ => d) g a h).2
    rintro ⟨K,T,v,l⟩
    exact (not_lt.mpr (((G.move D _).nonneg S T).trans
      (u.lower K T v.2.1 v.1))) l
  · rintro ⟨h,t⟩ i p
    apply (lim i p).greatest
    refine ⟨fun j q => (h i p).trans (c.short i j q),?_⟩
    intro K T z
    have u : 0 ≤ slack w (G.move D b) B S K T := le_of_not_gt (fun l =>
      t ⟨K,T,z.aug,l⟩)
    rw [z.slack_move] at u
    have := h i p
    omega

end NR53.Locations
