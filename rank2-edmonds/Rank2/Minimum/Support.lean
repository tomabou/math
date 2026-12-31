import Rank2.Jet.Mark

/-! Each nonzero axis of a group sees all sites assigned to it. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}


theorem Flat.present (hv : H.Valid) (ha : H.axis e ≠ 0) : e ∈ H.toRoute.roots := by
  by_contra hn
  apply ha
  funext r
  by_cases hr : r ∈ H.live
  · have he : H.root r ≠ e := fun he => hn (he ▸ hv.anchor hr)
    simp [axis,he]
  simp [axis,hv.dead hr]

theorem Flat.present_at (hv : H.Valid) (ha : H.axis e ≠ 0) : H.axis e e ≠ 0 := by
  obtain ⟨he,hr⟩ := mem_filter.mp (present hv ha)
  simpa [axis,hr] using (hv.nz _).mpr he

theorem Clean.covers (hl : Clean g h B D l) (ha : l.flat.axis (j,α) ≠ 0)
    (hi : i ∈ l.flat.toRoute.zone j) : Hits (l.flat.axis (j,α)) i := by
  obtain ⟨β,hb,hr⟩ := Route.zone_eq.mp hi
  let γ := (l.flat.root (i,β)).2
  have hr' : l.flat.root (i,β) = (j,γ) := Prod.ext hr rfl
  by_cases he : γ = α
  · exact ⟨β,by simpa [Flat.axis,hr',he] using (hl.valid.nz _).mpr hb⟩
  obtain ⟨ha₀,ha₁⟩ := mem_filter.mp (Flat.present hl.valid ha)
  have hd : (j,γ) ∈ l.flat.toRoute.roots := hr' ▸ hl.valid.anchor hb
  obtain ⟨hb₀,hb₁⟩ := mem_filter.mp hd
  have hne : l.flat.root (j,α) ≠ l.flat.root (j,γ) := by rw [ha₁,hb₁];simp [Ne.symm he]
  have hs := hl.singles ha₀ hb₀ hne γ (i,β)
  rw [hr',Pi.single_eq_same,mul_one] at hs
  have hij : i = j := by
    by_contra hn
    have h₀ : (i,β) ≠ (j,γ) := by simp [hn]
    rw [Pi.single_eq_of_ne h₀] at hs
    exact (hl.valid.nz _).mpr hb hs.symm
  subst i
  exact ⟨α,Flat.present_at hl.valid ha⟩

theorem nontrivial_axis (hv : Hits (trail B x a) i) : a ≠ 0 := by
  rintro rfl
  obtain ⟨c,hc⟩ := hv
  simp [trail] at hc

theorem Pocket.excludes (hs : Pocket H.toRoute i S) (hv : H.Valid)
    (ht : H.toRoute.Split) (hj : i ≠ j) (hr : Within S x) :
    ∀ k, x k ≠ 0 → ¬ Hits (H.axis (j,α)) k := by
  intro k hk hh
  have hf := (Flat.hits_axis hv).mpr ⟨α,hh⟩
  exact hj (ht ((hs.mem (Route.dead_outside hf)).mp (hr k hk)) hf)

theorem Pocket.off_axis (hs : Pocket l.flat.toRoute i S) (hl : Clean g h B D l)
    (ha : l.flat.axis (i,α) ≠ 0) :
    ∀ j ∈ S, ¬ Hits (l.flat.axis (i,α)) j → j ∈ l.flat.toRoute.dead := by
  intro j hj hn
  exact (mem_union.mp (hs.limit hj)).resolve_left (mt (hl.covers ha) hn)

end Rank2.Local

