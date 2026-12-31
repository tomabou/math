import Rank2.Local.Directions

/-! A normalized representation of the intersection of the stored
two-coordinate equations. The route is finite control, the weights are
data. No division of a nonzero row by a zero pivot is needed. -/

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

structure Route (m : ℕ) where
  root : Line m → Line m
  live : Finset (Line m)

structure Flat (m : ℕ) (K : Type) extends Route m where
  wt : Line m → K

def Route.roots (S : Route m) := S.live.filter fun i => S.root i = i

def Route.fiber (S : Route m) (r : T) := S.live.filter fun i => S.root i = r

namespace Flat
variable {H H' : Flat m K} {t : Eqn m K}

structure Valid (H : Flat m K) : Prop where
  nz : ∀ i, H.wt i ≠ 0 ↔ i ∈ H.live
  up : ∀ i ∈ H.live, H.root (H.root i) = H.root i
  one : ∀ i ∈ H.live, H.wt (H.root i) = 1

def law (H : Flat m K) (i : T) : Eqn m K := ⟨i,H.root i,H.wt i⟩

def In (H : Flat m K) (v : T → K) := ∀ i, v i = H.wt i * v (H.root i)

def axis (H : Flat m K) (r i : T) := if H.root i = r then H.wt i else 0

theorem In.law (h : H.In v) (i : T) : (H.law i).Holds v := h i

theorem In.zero (H : Flat m K) : H.In 0 := by intro i; simp

theorem In.add (hu : H.In u) (hv : H.In v) : H.In (u+v) := by
  intro i; rw [Pi.add_apply,Pi.add_apply,hu i,hv i,mul_add]

theorem In.sub (hu : H.In u) (hv : H.In v) : H.In (u-v) := by
  intro i; rw [Pi.sub_apply,Pi.sub_apply,hu i,hv i,mul_sub]

theorem In.scale (hv : H.In v) (c : K) : H.In (c • v) := by
  intro i; rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hv i,mul_left_comm]

theorem Valid.dead (h : H.Valid) (he : e ∉ H.live) : H.wt e = 0 :=
  not_not.mp (mt (h.nz e).mp he)

theorem Valid.anchor (h : H.Valid) (he : e ∈ H.live) : H.root e ∈ H.toRoute.roots := by
  exact Finset.mem_filter.mpr ⟨(h.nz _).mp (by rw [h.one _ he]; exact one_ne_zero),h.up _ he⟩

theorem Valid.axis (h : H.Valid) (r : T) : H.In (H.axis r) := by
  intro i
  by_cases he : i ∈ H.live
  · simp only [Flat.axis,h.one _ he,h.up _ he,mul_ite,mul_one,mul_zero]
  · simp [Flat.axis,h.dead he]

theorem axis_self (H : Flat m K) (e : T) : H.axis (H.root e) e = H.wt e := by simp [axis]

theorem Valid.alive (h : H.Valid) :
    e ∈ H.live ↔ ∃ v, H.In v ∧ v e ≠ 0 := by
  constructor
  · intro he
    exact ⟨_,h.axis (H.root e),by rw [axis_self]; exact (h.nz e).mpr he⟩
  · rintro ⟨v,hv,he⟩
    exact (h.nz e).mp (fun hw => he (by rw [hv e,hw,zero_mul]))

theorem Valid.roots (h : H.Valid) :
    e ∈ H.toRoute.roots ↔ H.root e = e ∧ H.wt e = 1 := by
  rw [Route.roots,Finset.mem_filter]
  exact ⟨fun ⟨he,ha⟩ => ⟨ha,ha ▸ h.one _ he⟩,fun ⟨he,ha⟩ =>
    ⟨(h.nz _).mp (ha.symm ▸ one_ne_zero),he⟩⟩

theorem Valid.live_mono (h : H.Valid) (h' : H'.Valid) (hs : ∀ v, H'.In v → H.In v) :
    H'.live ⊆ H.live := by
  intro i hi
  obtain ⟨v,hv,he⟩ := h'.alive.mp hi
  exact h.alive.mpr ⟨v,hs _ hv,he⟩

theorem by_basis (h : H.Valid) (ht : ∀ r ∈ H.toRoute.roots, t.Holds (H.axis r)) :
    Must H.In t := by
  intro v hv
  unfold Eqn.Holds
  by_cases hl : t.l ∈ H.live
  · have hh := ht _ (h.anchor hl)
    rw [Eqn.Holds,axis_self,axis] at hh
    split at hh
    next he =>
      rw [hv t.l,hv t.r,he,hh,mul_assoc]
    next => exact ((h.nz _).mpr hl (by rwa [mul_zero] at hh)).elim
  · rw [hv t.l,h.dead hl,zero_mul,hv t.r,← mul_assoc]
    by_cases hr : t.r ∈ H.live
    · have hh := ht _ (h.anchor hr)
      rw [Eqn.Holds,axis_self,axis,h.dead hl,ite_self] at hh
      rw [← hh,zero_mul]
    · rw [h.dead hr,mul_zero,zero_mul]

theorem axis_support (h : H.Valid) :
    H.axis r e ≠ 0 ↔ e ∈ H.toRoute.fiber r := by
  by_cases he : H.root e = r <;> simp [axis,Route.fiber,he,h.nz]

theorem closed (H : Flat m K) : Closed H.In :=
  fun _ hv i => hv (H.law i) (fun _ hu => hu.law _)

end Flat
end Rank2.Local
