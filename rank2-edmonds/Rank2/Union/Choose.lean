import Rank2.Union.Join

/-! At most two scalar tests decide whether to keep, kill or join.
Endpoint information is finite control. -/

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

structure Ends (m : ℕ) where
  l : Line m
  r : Line m
  link : Bool

def Ends.eqn (e : Ends m) (c : K) : Eqn m K := ⟨e.l,e.r,c⟩

structure Change (m : ℕ) where
  i : Line m
  j : Line m
  off : Bool

def kill (r : T) : Change m := ⟨r,r,true⟩

def select (R : Route m) (e : Ends m) (same : Bool) : Option (Change m) :=
  if e.l ∈ R.live then
    if e.link = true ∧ e.r ∈ R.live then
      if R.root e.l = R.root e.r then
        if same then none else some (kill (R.root e.l))
      else some ⟨R.root e.l,R.root e.r,false⟩
    else some (kill (R.root e.l))
  else if e.link = true ∧ e.r ∈ R.live then some (kill (R.root e.r)) else none

namespace Flat
variable {H : Flat m K} {t : Ends m} {s : Bool} {d : Change m}

def factor (H : Flat m K) (t : Ends m) (c : K) (d : Change m) :=
  if d.off then 0 else c * H.wt t.r / H.wt t.l

def applyChange (H : Flat m K) (t : Ends m) (c : K) (d : Change m) :=
  H.move d.i d.j d.off (H.factor t c d)

structure Checks (H : Flat m K) (t : Ends m) (c : K) (s : Bool) : Prop where
  link : t.link = true ↔ c ≠ 0
  same : s = true ↔ H.wt t.l = c * H.wt t.r

theorem Checks.product (h : H.Valid) (a : H.Checks t c s) :
    t.link = true ∧ t.r ∈ H.live ↔ c * H.wt t.r ≠ 0 := by
  rw [mul_ne_zero_iff,a.link,h.nz]

theorem Checks.none (h : H.Valid) (a : H.Checks t c s) (hs : select H.toRoute t s = none) :
    Must H.In (t.eqn c) := by
  intro v hv
  change v t.l = c * v t.r
  rw [hv t.l,hv t.r,← mul_assoc]
  unfold select at hs
  split at hs
  · split at hs
    · split at hs
      next hr =>
        cases s with
        | true => rw [a.same.mp rfl,hr]
        | false => simp at hs
      next => contradiction
    · contradiction
  next hl =>
    split at hs
    · contradiction
    next hr =>
      have he := not_not.mp (mt (a.product h).mpr hr)
      rw [h.dead hl,he,zero_mul,zero_mul]

structure Picked (H : Flat m K) (t : Ends m) (c : K) (d : Change m) : Prop where
  step : H.Step d.i d.j d.off (H.factor t c d)
  holds : ∀ v, H.In v → ((t.eqn c).Holds v ↔ v d.i = H.factor t c d * v d.j)
  entry : (t.l ∈ H.live ∧ d.i = H.root t.l) ∨
    (t.l ∉ H.live ∧ c ≠ 0 ∧ t.r ∈ H.live ∧ d.i = H.root t.r)
  join : d.off = false →
    t.l ∈ H.live ∧ t.r ∈ H.live ∧ c ≠ 0 ∧ d.i = H.root t.l ∧ d.j = H.root t.r

theorem kill_step (h : H.Valid) (he : e ∈ H.live) :
    H.Step (H.root e) (H.root e) true 0 :=
  ⟨h.anchor he,by simp,fun hn => (hn rfl).elim⟩

theorem Picked.rep (h : H.Valid) (hp : H.Picked t c d) :
    (H.applyChange t c d).In v ↔ H.In v ∧ (t.eqn c).Holds v := by
  rw [applyChange,hp.step.rep h]
  exact and_congr_right fun hv => (hp.holds _ hv).symm

theorem Picked.valid (h : H.Valid) (hp : H.Picked t c d) : (H.applyChange t c d).Valid :=
  hp.step.valid h

theorem Checks.kill_left (h : H.Valid) (hl : t.l ∈ H.live)
    (hkill : ∀ v, H.In v → ((t.eqn c).Holds v ↔ v (H.root t.l) = 0)) :
    H.Picked t c (kill (H.root t.l)) := by
  refine ⟨kill_step h hl,fun v hv => ?_,Or.inl ⟨hl,rfl⟩,by simp [kill]⟩
  simp only [kill,factor,ite_true,zero_mul]
  exact hkill _ hv

theorem Checks.some (h : H.Valid) (a : H.Checks t c s)
    (hs : select H.toRoute t s = some d) : H.Picked t c d := by
  unfold select at hs
  split at hs
  next hl =>
    have hn := (h.nz _).mpr hl
    split at hs
    next hr =>
      have hc := a.link.mp hr.1
      have hv := (a.product h).mp hr
      split at hs
      next he =>
        cases s with
        | true => simp at hs
        | false =>
          simp only [Bool.false_eq_true,ite_false,Option.some.injEq] at hs
          subst d
          have ht : H.wt t.l ≠ c * H.wt t.r := fun ht => Bool.false_ne_true (a.same.mpr ht)
          apply Checks.kill_left h hl
          intro v hv
          change v t.l = c * v t.r ↔ _
          rw [hv t.l,hv t.r,← mul_assoc,← he,← sub_eq_zero,← sub_mul,mul_eq_zero]
          simp [sub_ne_zero.mpr ht]
      next he =>
        cases hs
        refine ⟨⟨h.anchor hl,?_,fun _ => ⟨h.anchor hr.2,he⟩⟩,?_,Or.inl ⟨hl,rfl⟩,
          fun _ => ⟨hl,hr.2,hc,rfl,rfl⟩⟩
        · simp [factor,div_ne_zero hv hn]
        · intro v hu
          change v t.l = c * v t.r ↔ v (H.root t.l) = c * H.wt t.r / H.wt t.l * v (H.root t.r)
          rw [hu t.l,hu t.r,← mul_assoc,div_mul_eq_mul_div,eq_div_iff hn,mul_comm (v _)]
    next hr =>
      cases hs
      have hv := not_not.mp (mt (a.product h).mpr hr)
      apply Checks.kill_left h hl
      intro v hu
      change v t.l = c * v t.r ↔ _
      rw [hu t.l,hu t.r,← mul_assoc,hv,zero_mul,mul_eq_zero]
      simp [hn]
  next hl =>
    split at hs
    next hr =>
      cases hs
      refine ⟨kill_step h hr.2,?_,Or.inr ⟨hl,a.link.mp hr.1,hr.2,rfl⟩,by simp [kill]⟩
      intro v hu
      change v t.l = c * v t.r ↔ v (H.root t.r) = (0:K)*v (H.root t.r)
      rw [hu t.l,hu t.r,← mul_assoc,h.dead hl,zero_mul,zero_mul,eq_comm,mul_eq_zero]
      simp [(a.product h).mp hr]
    · contradiction
end Flat
end Rank2.Local
