import NR15.Tier.WqMove
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Vote
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m b l t : ℕ}
  {x y : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Spin
open scoped Classical
variable {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}
variable {e : Fin m ↪ Fin n} {a h : Fin m}
open Branched.Restitch
set_option maxHeartbeats 1000000

variable {Y Y' : Type} {u : Route F n Y} {v : Route F n Y'} {f : Fin n → F}
  {color : Fin n → Bool} {P : Fin n → ℤ} {c : ℤ}
set_option maxHeartbeats 1200000

structure Beam (u : Route F n Y) (k : ℕ) (f : Fin n → F) : Prop where
  base : f (u.top k) = 1
  bound : ∀ i ∈ u.zone k, f i ≠ 0 → u.price k (u.top k) ≤ u.price k i
  inner : ∀ i ∈ u.zone k, i ≠ u.top k →
    u.price k i - u.price k (u.top k) < 2*(u.dur k:ℤ) → f i = u.col k i

def Raised (u : Route F n Y) (k : ℕ) (f : Fin n → F) (c : ℤ) :=
  ∀ i ∈ u.zone k, f i - u.col k i * f (u.top k) ≠ 0 → c ≤ u.price (k+1) i

structure Alike (u : Route F n Y) (v : Route F n Y') (k l : ℕ) : Prop where
  zone : u.zone k = v.zone l
  width : u.dur k = v.dur l
  fees : ∀ i ∈ u.zone k, u.price k i = v.price l i

theorem Raised.low (z : Raised v l f (c + (v.dur l:ℤ))) (r : Row v color l)
    (g : i ∈ v.zone l) (e : i ≠ v.top l) (b : v.price l i - c < 2*(v.dur l:ℤ)) :
    f i = v.col l i * f (v.top l) := by
  apply sub_eq_zero.mp
  by_contra a
  have d := z i g a
  rw [r.costs,ite_eq_left g,Wedge.stretch,ite_eq_right (Ne.symm e)] at d
  omega

theorem contend (a : Row u color k) (b : Row v color l) (w : Alike u v k l)
    (d : Beam u k f)
    (z : Raised v l f (u.price k (u.top k) + (v.dur l:ℤ)))
    (r : u.top k ≠ v.top l) :
    u.price k (u.top k) = u.price k (v.top l) ∧ v.price l (u.top k) = v.price l (v.top l) ∧
    u.col k (v.top l) ≠ 0 ∧ v.col l (u.top k) ≠ 0 := by
  have s := a.held
  have t := b.held
  rw [← w.zone] at t
  have h := w.fees _ s
  have m := w.fees _ t
  have y := z.low b (w.zone ▸ s) r (by have := b.positive;omega)
  rw [d.base] at y
  have g : v.col l (u.top k) ≠ 0 := fun e => by simp [e] at y
  have q : f (v.top l) ≠ 0 := fun e => by simp [e] at y
  have r₁ := d.bound _ t q
  have r₂ := (b.support _ g).2.2
  have r₃ := a.positive
  exact ⟨by omega,by omega,by rwa [← d.inner _ t r.symm (by omega)],g⟩

theorem determined (a : Row u color k) (b : Row v color l) (w : Alike u v k l)
    (e : HalfOpen u k) (g : HalfOpen v l)
    (d : Beam u k f)
    (z : Raised v l f (u.price k (u.top k) + (v.dur l:ℤ)))
    (r : u.top k = v.top l) : u.col k = v.col l := by
  funext i
  have t := w.fees _ a.held
  by_cases p : i = v.top l
  · rw [p,← r,a.off,r,b.off]
  by_cases m : i ∈ u.zone k
  · have y := w.fees _ m
    by_cases j : u.price k i - u.price k (u.top k) < 2*(u.dur k:ℤ)
    · have x := z.low b (w.zone ▸ m) p (by rw [← y,← w.width];exact j)
      rw [← r,d.base,mul_one] at x
      exact (d.inner _ m (by rwa [r]) j).symm.trans x
    have x := mt (e i) j
    rw [w.width,y,t,r] at j
    exact (not_not.mp x).trans (not_not.mp (mt (g i) j)).symm
  exact (by_contra (fun v => m (a.support _ v).1) : u.col k i = 0).trans
    (by_contra (fun v => m (w.zone.symm ▸ (b.support _ v).1)) : v.col l i = 0).symm

end NR15.Vote
