import Rank2.OnlinePhase.Interface
import Rank2.OnlineAssets.Stock
import Rank2.Forest.UpperUniform

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Rank2.OnlineOverall
open Polynomial Online Forest Forest.Epoch OnlineAssets OnlineSchedule
open OnlinePhase (Evaluation)
variable {n p m b k q c t a d l L u v z : ℕ} {f : Rates}
    {H : Hardware} {β γ α ε η D : ℝ} {s : Bool}

@[noinline,nospecialize] def leftMono (g : Guard (Meso.Delay.Handler m n p a))
    (e : ∀ (I : Type) [Fintype I] [Address I] [Listing I], Listing.fee I ≤ 32 →
      ∀ x, EC (g.spec.left I x) c t) (hc : c ≤ k) (ht : t ≤ u) :
    ∀ (I : Type) [Fintype I] [Address I] [Listing I], Listing.fee I ≤ 32 →
      ∀ x, EC (g.spec.left I x) k u :=
  fun I _ _ _ h x => (e I h x).mono hc ht

@[noinline,nospecialize] def rightMono (g : Guard (Meso.Delay.Handler m n p a))
    (e : ∀ (I : Type) [Fintype I] [Address I] [Listing I], Listing.fee I ≤ 32 →
      ∀ x, EC (g.spec.right I x) c t) (hc : c ≤ k) (ht : t ≤ u) :
    ∀ (I : Type) [Fintype I] [Address I] [Listing I], Listing.fee I ≤ 32 →
      ∀ x, EC (g.spec.right I x) k u :=
  fun I _ _ _ h x => (e I h x).mono hc ht

@[noinline,nospecialize] def coreMono (g : Guard (Meso.Delay.Handler m n p a))
    (e : ∀ (I : Type) [Fintype I] [Address I] [Listing I], Listing.fee I ≤ 32 →
      ∀ x, EC (g.spec.core I x) c t) (hc : c ≤ k) (ht : t ≤ u) :
    ∀ (I : Type) [Fintype I] [Address I] [Listing I], Listing.fee I ≤ 32 →
      ∀ x, EC (g.spec.core I x) k u :=
  fun I _ _ _ h x => (e I h x).mono hc ht

@[noinline,nospecialize] def partMono (g : Guard (Meso.Delay.Handler m n p a))
    (e : ∀ (s : ℕ) (I J : Type) [Fintype I] [Fintype J] [Address I] [Address J]
    [Listing I] [Listing J], Listing.fee I ≤ 32 → Listing.fee J ≤ 32 →
    ∀ x y, EC (g.spec.part s I J x y) c t) (hc : c ≤ k) (ht : t ≤ u) :
    ∀ (s : ℕ) (I J : Type) [Fintype I] [Fintype J] [Address I] [Address J]
    [Listing I] [Listing J], Listing.fee I ≤ 32 → Listing.fee J ≤ 32 →
    ∀ x y, EC (g.spec.part s I J x y) k u :=
  fun r I J _ _ _ _ _ _ hi hj x y => (e r I J hi hj x y).mono hc ht

/-- The two sides of an online invocation have separate initial budgets.
Enlarge both coefficients before supplying the matched pair. -/
@[noinline,nospecialize] def accessGuard (g : Guard (Meso.Delay.Handler m n p a))
    (e : OnlineDelay.Access g.spec c t) (hc : c ≤ k) (ht : t ≤ u) (hu : u+1 ≤ k) :
    OnlineDelay.Access g.spec k u := by
  rcases e with ⟨center,⟨slot,hr⟩,⟨atMask⟩,left,core,right,part,shift⟩
  exact {
    center := center.mono hc ht
    base := ⟨fun i => (slot i).mono hc ht,hu⟩
    display := ⟨fun r x h => (atMask r x h).mono hc ht⟩
    left := leftMono g left hc ht
    core := coreMono g core hc ht
    right := rightMono g right hc ht
    part := partMono g part hc ht
    shift r σ := (shift r σ).mono hc ht }

@[macro_inline] def access {g : Meso.Delay.Handler m n p a}
    (e : OnlineDelay.Access g c t) (hc : c ≤ k) (ht : t ≤ u) (hu : u+1 ≤ k) :
    OnlineDelay.Access g k u :=
  Guard.call (P:=fun g : Meso.Delay.Handler m n p a =>
    OnlineDelay.Access g c t → OnlineDelay.Access g k u)
    (fun g x => accessGuard g x hc ht hu) g e

@[macro_inline] def raise {j : Design m n p} (b : Blueprint f j c t)
    (hc : c ≤ k) (ht : t ≤ u) (hu : u+1 ≤ k) : Blueprint f j k u :=
  { b with
    access := fun a ha => access (b.access a ha) hc ht hu
    full := fun r a hr ha => (b.full r a hr ha).mono hc ht }


@[noinline,nospecialize] def upgrade (f : Guard Rates) (T : Guard (Assets f.spec d m p))
    (P : Program T.spec a b) (hc : a ≤ k) (ht : b ≤ u) : Program T.spec k u :=
  P.mono hc ht

@[noinline,nospecialize] def improve (f : Guard Rates) (j : Guard (Design m n p))
    (v : Blueprint f.spec j.spec c t) (hc : c ≤ k) (ht : t ≤ u) (hu : u+1 ≤ k) :
    Blueprint f.spec j.spec k u :=
  raise v hc ht hu

def multiplier (c t a b : ℕ) := c+t+a+b+1


/-- Execute the two bisections using the integer hundredths in the kit. -/
@[noinline,nospecialize] def widths (ξ : Guard (ℝ × ℝ))
    (pair : Pair ξ.spec.1 ξ.spec.2) (m : ℕ) : Run (ℕ × ℕ) :=
  let y := sizeAt (width m) pair.row
  let z := sizeAt (width m) pair.col
  .step (y.val,z.val) (y.work+z.work+256)

theorem widths_eq (ξ : Guard (ℝ × ℝ)) (pair : Pair ξ.spec.1 ξ.spec.2) (m : ℕ) :
    widths ξ pair m = sizes pair m := rfl

@[noinline,nospecialize] def make (ξ : Guard (ℝ × ℝ)) (f : Guard Rates)
    (j : Guard (Design m n p)) (K : Kit f.spec H s ξ.spec.1 ξ.spec.2 c t)
    (k : ℕ) (v : Placed H s ξ.spec.1 ξ.spec.2 k L j.spec)
    (z : ℕ × ℕ) (hz : z = (widths ξ K.pair m).val) :
    Blueprint f.spec j.spec c t :=
  physical (β:=ξ.spec.1) (x:=ξ.spec.2) K.supply K.engine K.flag k
    (by rw [K.fixed,K.isSingle];exact v) z.1 z.2
    (congrArg Prod.fst (hz.trans (sizes_ok K.pair m).1))
    (congrArg Prod.snd (hz.trans (sizes_ok K.pair m).1))


theorem shift {z N X Y : ℕ} (h : Credit N (q * limit (m+1)) 0 X Y)
    (hz : z+16 ≤ 8192*limit (width m)) :
    Credit N ((q+1)*limit (m+1)) ((q+1)*limit (m+1)) X (z+16+Y) := by
  exact (withSetup h hz).mono (by rw [Nat.succ_mul];omega)
    (by rw [width,Nat.add_comm 1 m,Nat.succ_mul];omega)

theorem shift' {z N X Y : ℕ} (h : Credit N (q * limit (m+1)) 0 X Y)
    (hz : z+16 ≤ 8192*limit (width m)) :
    Credit N ((q+1)*limit (d+m+p+1)) ((q+1)*limit (d+m+p+1)) X (z+16+Y) := by
  exact (shift h hz).mono
    (Nat.mul_le_mul_left _ (limit_mono (by omega)))
    (Nat.mul_le_mul_left _ (limit_mono (by omega)))

/-- Both dimensions are computed with charged integer bisections.
Only the executable parameters and the two routines survive erasure. -/
@[noinline,nospecialize] def invoke (ξ : Guard (ℝ × ℝ)) (f : Guard Rates) (T : Guard (Assets f.spec d m p))
    (j : Guard (Design m n p)) (e : Evaluation (multiplier c t a b) (t+b) q)
    (P : Program T.spec a b) (K : Kit f.spec H s ξ.spec.1 ξ.spec.2 c t)
    (k : ℕ) (v : Placed H s ξ.spec.1 ξ.spec.2 k L j.spec) :
    EC (OnlinePhase.phase T.spec j.spec) ((q+1)*limit (m+1)) ((q+1)*limit (m+1)) := by

  let u := fun z hz => e.execute d m n p f T j
    (upgrade f T P (by unfold multiplier;omega) (Nat.le_add_left ..))
    (improve f j (make ξ f j K k v z hz) (by unfold multiplier;omega)
      (Nat.le_add_right ..) (by unfold multiplier;omega))
  exact {
    run h x :=
      let z := widths ξ K.pair m
      let y := (u z.val rfl).run h x
      ⟨y.val,z.work+16+y.work,y.peak⟩
    ok := by
      intro K' _ _ N h x y hx
      have hr := (u _ rfl).ok h hx
      exact ⟨hr.rep,hr.peak,shift hr.paid (sizes_ok K.pair m).2.1⟩
    same := by
      intro K' _ _ h h' x
      have hr := (u _ rfl).same h h' x
      exact ⟨hr.1,congrArg ((widths ξ K.pair m).work+16+·) hr.2⟩ }

@[noinline,nospecialize] def localStep (ξ : Guard (ℝ × ℝ)) (f : Guard Rates) (T : Guard (Assets f.spec d m p))
    (j : Guard (Design m 0 p)) (e : Evaluation (multiplier c t a b) (t+b) q)
    (P : Program T.spec a b) (K : Kit f.spec H s ξ.spec.1 ξ.spec.2 c t)
    (v : Placed H s ξ.spec.1 ξ.spec.2 1 L j.spec) :
    OnlineLocal.StationRun.Works (OnlinePhase.step T.spec j.spec)
      ((q+1)*limit (d+m+p+1)) ((q+1)*limit (d+m+p+1)) := by
  intro state
  let u := fun z hz => e.localStep d m p f T j
    (upgrade f T P (by unfold multiplier;omega) (Nat.le_add_left ..))
    (improve f j (make ξ f j K 1 v z hz) (by unfold multiplier;omega)
      (Nat.le_add_right ..) (by unfold multiplier;omega)) state
  exact {
    run h x :=
      let z := widths ξ K.pair m
      let y := (u z.val rfl).run h x
      ⟨y.val,z.work+16+y.work,y.peak⟩
    ok := by
      intro K' _ _ N h x y hx
      cases (u _ rfl).ok h hx with
      | fail he hv hh => exact .fail he hv (shift' hh (sizes_ok K.pair m).2.1)
      | send he hv hr hh => exact .send he hv hr (shift' hh (sizes_ok K.pair m).2.1)
    same := by
      intro K' _ _ h h' x
      have hr := (u _ rfl).same h h' x
      exact ⟨hr.1,congrArg ((widths ξ K.pair m).work+16+·) hr.2⟩ }

end Rank2.OnlineOverall
