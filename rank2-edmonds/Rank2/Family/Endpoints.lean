import Rank2.Family.Grouping

/-! Even an equation on one scalar slot relates the activity of the two
whole sites. This requires a witness at its time of registration. -/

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

theorem clip_scalar (hne : e ≠ r) (hv : Clip B D P v) (hv' : v e ≠ 0)
    (ha : Clip B D P a) (hi : Hits a e.1)
    (hs : ∀ u, Clip B D P u → u e = c * u r) : a e ≠ 0 := by
  rcases class_or_free (proj P K * B) (proj P K * D) e.1 with ⟨s,hh⟩|hf
  · obtain ⟨α,hα⟩ := hi
    have ht := hh.line hv ha e (e.1,α)
    simp only [cut,hh.mem,ite_true] at ht
    intro he
    rw [he,mul_zero] at ht
    exact mul_ne_zero hv' hα ht
  · have ht := hs _ (hf e.2)
    change (Pi.single e (1:K) : T → K) e = c * (Pi.single e (1:K) : T → K) r at ht
    simp [Pi.single_eq_of_ne (Ne.symm hne)] at ht

theorem Genuine.both (ht : Genuine B D P t) (ha : Clip B D P a) :
    Hits a t.l.1 ↔ Hits a t.r.1 := by
  by_cases h : t.l = t.r
  · rw [h]
  have hc : t.c ≠ 0 := fun he => h (ht.kill he).symm
  obtain ⟨v,hv,hv'⟩ := ht.active hc
  have hz : v t.r ≠ 0 := by
    intro he
    exact hv' ((ht.source _ hv).trans (by rw [he,mul_zero]))
  have hs := ht.source _ ha
  rw [Eqn.Holds] at hs
  constructor
  · intro hi
    have hh := clip_scalar h hv hv' ha hi (c:=t.c) ht.source
    exact ⟨t.r.2,fun he => hh (hs.trans (by rw [he,mul_zero]))⟩
  · intro hi
    have hh := clip_scalar (Ne.symm h) hv hz ha hi (c:=t.c⁻¹) (by
      intro u hu
      have he := ht.source _ hu
      rw [Eqn.Holds] at he
      rw [he,inv_mul_cancel_left₀ hc])
    exact ⟨t.l.2,hs.symm ▸ mul_ne_zero hc hh⟩

theorem Flat.hits_axis (hv : H.Valid) :
    i ∈ H.toRoute.zone j ↔ ∃ γ, Hits (H.axis (j,γ)) i := by
  rw [Route.zone_eq]
  constructor
  · rintro ⟨α,ha,rfl⟩
    exact ⟨(H.root (i,α)).2,α,by rw [Prod.mk.eta,Flat.axis_self]; exact (hv.nz _).2 ha⟩
  · rintro ⟨γ,α,ha⟩
    simp only [Flat.axis,ne_eq,ite_eq_right_iff,not_forall] at ha
    obtain ⟨he,ha⟩ := ha
    exact ⟨α,(hv.nz _).1 ha,congrArg Prod.fst he⟩

theorem Clean.ends (hl : Clean g h B D l) (he : l.recs e = some o) (hv : l.flat.In v) :
    Hits v o.ends.l.1 ↔ Hits v o.ends.r.1 :=
  (hl.cited.proper _ _ he).both (hl.cited.accounted _ _ he _ hv)

theorem Clean.peers (hl : Clean g h B D l) (he : l.recs e = some o) :
    o.ends.l.1 ∈ l.flat.toRoute.zone j ↔ o.ends.r.1 ∈ l.flat.toRoute.zone j := by
  simp only [Flat.hits_axis hl.valid]
  exact exists_congr fun _ => hl.ends he (hl.valid.axis _)

theorem Clean.dead (hl : Clean g h B D l) (he : l.recs e = some o) :
    o.ends.l.1 ∈ l.flat.toRoute.dead ↔ o.ends.r.1 ∈ l.flat.toRoute.dead := by
  apply not_iff_not.mp
  simp only [Flat.active hl.valid]
  exact exists_congr fun _ => and_congr_right fun hv => hl.ends he hv

end Rank2.Local

