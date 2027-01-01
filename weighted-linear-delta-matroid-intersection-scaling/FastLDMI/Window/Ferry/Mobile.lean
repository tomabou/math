import FastLDMI.Window.Ferry.Screen
import FastLDMI.Distance.Walk

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ferry
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric
variable {T I W K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K]
  {B : Tree T W} {S : Chart T I K} {D E : MatrixD (Axes T I) W}
  {P : Tier.Book (Axes T I) K} {Y : Tier.Bin (Axes T I) K}
  {L M : Polar.Change (Axes T I) K}
  {x y z : Store (Axes T I) K} {F J : Finset W} {t : Finset T}
  {A : Mat (Axes T I) K} {X : Matrix (Axes T I) (Axes T I) K}
  {u c θ l : ℤ} {d n N : ℕ} {i j : T} {a : Axes T I}
  {R : Axes T I → Prop} {σ τ : W → ℕ}
  {h : Axes T I → Bool}
  {β : MM.Bank} {ε γ : ℝ}

def Mobile (B : Tree T W) (D : MatrixD (Axes T I) W) (x : Store (Axes T I) K)
    (σ : W → ℕ) :=
  Placed (sites (B.shorten σ) (Distance.shift B σ D)) (fare (B.shorten σ)) x.toBed

theorem Mobile.zero (g : Grid B t D) (q : Placed (sites B D) (fare B) x.toBed) :
    Mobile B D x 0 := by
  unfold Mobile
  rw [no_change]
  have h : sites B (Distance.shift B 0 D) = sites B D := by
    funext i
    exact same_iff.mpr (still (g.label i))
  rw [h]
  exact q

theorem Mobile.tilt (p : Mobile B D x σ) (e : Reshape P Y R x y X) :
    Mobile B D y σ := mirror e.mirror p

theorem mobile_step {δ : Motion.Decision (Axes T I) K}
    (s : B.Shape) (g : Grid B t D) (p : Placed (sites B D) (fare B) x.toBed)
    (w : Step P Y R (terms I (moving B t F)) c θ x L δ)
    (k : B.Legal (duration F 1)) :
    Mobile B D (move P.mate x δ 1) (duration F 1) := by
  refine transfer w p (fun _ _ => positive) (retreat s k g.label ?_ ?_)
  · exact fun i => clear_unit (fun j => by unfold duration;split <;> decide) _
  intro i a
  obtain ⟨j,v,rfl⟩ := mem_image.mp a
  obtain ⟨h,k⟩ := mem_filter.mp v
  exact ⟨_,s.placed j,g.live j h,by simp [duration,k]⟩

theorem mobile (s : B.Shape) (g : Grid B t D) (p : Placed (sites B D) (fare B) x.toBed)
    (w : Trip P Y R (terms I (moving B t F)) c θ x L l y M X)
    (k : B.Legal (duration F l.toNat)) : Mobile B D y (duration F l.toNat) := by
  induction w with
  | zero => rw [show (0 : ℤ).toNat = 0 from rfl,duration_zero];exact Mobile.zero g p
  | align w q ih => exact (ih k).tilt q
  | @shift l y M A δ w v ih =>
    have e : (l+1).toNat = l.toNat+1 := by have := w.nonneg; omega
    rw [e,←duration_add] at k ⊢
    have k₀ := legal_left k
    have k₁ := legal_right k
    have a := mobile_step (s.shorten _) (g.projected s k₀) (ih k₀) v k₁
    unfold Mobile at a
    rw [shift_shift s k₁,shorten_add] at a
    exact a

theorem same_pos (g : Grid B t D) (s : B.Shape) (p : B.Clean (B.pos i))
    (v : i ∈ t) (q : j ∈ t) (e : sites B D (inl i) = sites B D (inl j)) :
    B.pos i = B.pos j := by
  have u := (g.label (inl i)).from (s.placed i) (g.live _ v) (s.placed j)
  have h := same_iff.mp e _ (s.placed j)
  rw [g.live _ q,u] at h
  exact (p.zero s rfl h).symm

end Ferry

end
end FastLDMI.Gliding
