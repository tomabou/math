import FastLDMI.Summit.Ready

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Summit
open Polar Arbor Global Global.Marked Pulse
noncomputable section
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A : Mat (Axes T I) K} {y : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G H : Square T I K}
    {N M u R τ β fee n : ℕ} {kern : MM.Kernels} {v : Axis (Axes T I)}
    {t : Finset T} {d : Finset I}
    {ε b c : ℝ} {m i : ℕ} {data : Label m i}
variable [DecidableEq K]
variable {S₁ S₂ : ℝ}


def funds (q : Arithmetic ε) (N : ℕ) := q.fuel (4*N) + q.exchange N

theorem grant (q : Arithmetic ε) (sz : Tier.Service.Size n N M u) :
    1 ≤ funds q N ∧ q.wide*(↑(M^2:ℕ):ℝ)^ε ≤ funds q N ∧
    q.thin*(↑(M^2:ℕ):ℝ)^ε ≤ funds q N := by
  obtain ⟨f,a,b⟩ := q.fuel_bounds (4*N)
  have r : (↑(M^2:ℕ):ℝ)^ε ≤ (↑(4*N:ℕ):ℝ)^ε :=
    Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr sz.height) q.valid.positive.le
  have h : q.fuel (4*N) ≤ funds q N := Nat.le_add_right ..
  exact ⟨f.trans h,(mul_le_mul_of_nonneg_left r q.valid.wide.pos.le).trans
    (a.trans (Nat.cast_le.mpr h)),(mul_le_mul_of_nonneg_left r q.valid.thin.pos.le).trans
    (b.trans (Nat.cast_le.mpr h))⟩

theorem plan (q : Arithmetic ε) (K : Type) [Field K] (h : Geometry m i N u data) :
    Glen.Plan q.kernels K (both m i) data.M (funds q N) (largeLimit N) := by
  obtain ⟨p,a,b⟩ := grant q h.size
  have n := h.size.large
  have c : (both m i).len ≤ N := by omega
  have e := h.log
  have r := Odd.bits_mono c
  unfold Scaling.bits at r
  exact ⟨h.size.high,by omega,by omega,c.trans h.size.cover,
    Batched.kernels q.valid p a b K,Parcel.supply q.valid p b K⟩

theorem scale (q : Arithmetic ε) (sz : Tier.Service.Size n N M u) :
    Redo.Scale q.kernels ε q.wide q.thin q.schur q.menu n n N ((largeLimit N+1)*M) M u u := by
  have h₁ := sz.large
  have h₂ := sz.pos
  exact ⟨q.valid,sz.pos,by omega,le_rfl,sz.cover,sz.fourth,sz.up,.inr
    (le_trans (by have := sz.large;omega : n ≤ N) sz.fourth)⟩

theorem costed (q : Arithmetic ε) (sz : Tier.Service.Size n N M u) :
    Reframe.Costed n N M (funds q N) (largeLimit N+1) q.schur q.menu ε := by
  have t := Tier.Service.currency q.valid.schur.pos.le q.valid.menu.pos.le q.valid.positive.le N
  have p : Tier.Service.rate q.schur q.menu ε N ≤ funds q N :=
    DTree.Admission.service.trans ((Nat.le_add_right ..).trans (Nat.le_add_left ..))
  exact ⟨by have := sz.large;omega,sz.cover,(grant q sz).1,by omega,t.odd.trans p,t.pivot.trans p⟩


end
end FastLDMI.Summit
