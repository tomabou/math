import Rank2.Register.Batch
/-! Partition the original sites using the roots of the normalized equations.
A site with two independent entries is necessarily isolated. -/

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

namespace Route

def zone (C : Route m) (j : Fin m) : Area m :=
  Finset.univ.filter fun i => ∃ α, (i,α) ∈ C.live ∧ (C.root (i,α)).1 = j

def dead (C : Route m) : Area m :=
  Finset.univ.filter fun i => ∀ α, (i,α) ∉ C.live

def groups (C : Route m) : Area m := Finset.univ.filter fun j => (C.zone j).Nonempty

def Split (C : Route m) : Prop := ∀ {i j k}, i ∈ C.zone j → i ∈ C.zone k → j = k

@[simp] theorem zone_eq : i ∈ C.zone j ↔ ∃ α, (i,α) ∈ C.live ∧ (C.root (i,α)).1 = j := by
  simp [zone]

@[simp] theorem dead_eq : i ∈ C.dead ↔ ∀ α, (i,α) ∉ C.live := by simp [dead]

@[simp] theorem groups_eq : j ∈ C.groups ↔ (C.zone j).Nonempty := by simp [groups]

theorem dead_outside (hi : i ∈ C.zone j) : i ∉ C.dead := by
  obtain ⟨α,ha,-⟩ := zone_eq.mp hi
  exact fun he => dead_eq.mp he α ha

theorem active (hi : i ∉ C.dead) : ∃ j, i ∈ C.zone j := by
  simp only [dead_eq,not_forall,not_not] at hi
  obtain ⟨α,ha⟩ := hi
  exact ⟨_,zone_eq.mpr ⟨_,ha,rfl⟩⟩

end Route

structure Clean (g : Gauge K) (h : ℕ) (B : Mid m K) (D : Matrix T J K)
    (l : Log m K) : Prop where
  sound : l.Sound g h
  cited : Records B D l

theorem Clean.valid (hl : Clean g h B D l) : l.flat.Valid := hl.sound.valid

theorem Flat.active (hH : H.Valid) :
    i ∉ H.toRoute.dead ↔ ∃ v, H.In v ∧ Hits v i := by
  simp only [Route.dead_eq,not_forall,not_not,hH.alive]
  exact ⟨fun ⟨α,v,hv,ha⟩ => ⟨v,hv,α,ha⟩,fun ⟨v,hv,α,ha⟩ => ⟨α,v,hv,ha⟩⟩

theorem Flat.at_root (_hH : H.Valid) (he : e ∈ H.live) :
    e.1 ∈ H.toRoute.zone (H.root e).1 := Route.zone_eq.mpr ⟨e.2,he,rfl⟩

theorem Flat.at_single (hv : H.In (Pi.single e (1:K))) : H.root e = e := by
  by_contra hn
  have hh := hv e
  simp [Pi.single_eq_of_ne hn] at hh

theorem Clean.singles (hl : Clean g h B D l)
    (ha : (i,α) ∈ l.flat.live) (hb : (i,β) ∈ l.flat.live)
    (hne : l.flat.root (i,α) ≠ l.flat.root (i,β)) (γ : Fin 2) :
    l.flat.In (Pi.single (i,γ) (1:K)) := by
  apply (hl.sound.rep _).mpr
  intro e o he
  apply (hl.cited.proper _ _ he).source
  rcases class_or_free (proj o.origin.past K * B) (proj o.origin.past K * D) i with ⟨s,hs⟩|hs
  · have hc := hs.line (hl.cited.accounted _ _ he _ (hl.valid.axis (l.flat.root (i,α))))
      (hl.cited.accounted _ _ he _ (hl.valid.axis (l.flat.root (i,β)))) (i,α) (i,β)
    simp only [cut,hs.mem,ite_true,Flat.axis,hne,Ne.symm hne,ite_false,mul_zero] at hc
    exact (mul_ne_zero ((hl.valid.nz _).2 ha) ((hl.valid.nz _).2 hb) hc).elim
  · exact hs γ

theorem Clean.twice (hl : Clean g h B D l)
    (ha : (i,α) ∈ l.flat.live) (hb : (i,β) ∈ l.flat.live)
    (hne : l.flat.root (i,α) ≠ l.flat.root (i,β)) (γ : Fin 2) :
    l.flat.root (i,γ) = (i,γ) := Flat.at_single (hl.singles ha hb hne _)

theorem Clean.split (hl : Clean g h B D l) : l.flat.toRoute.Split := by
  intro i j k hj hk
  obtain ⟨α,ha,rfl⟩ := Route.zone_eq.mp hj
  obtain ⟨β,hb,rfl⟩ := Route.zone_eq.mp hk
  by_cases he : l.flat.root (i,α) = l.flat.root (i,β)
  · exact congrArg Prod.fst he
  rw [hl.twice ha hb he,hl.twice ha hb he]

end Rank2.Local

