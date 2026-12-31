import Rank2.OnlineLoop.Observe
import Rank2.OnlineLoop.Move
import Rank2.OnlineLoop.Rest

/-! The resident lane, the initial survey and its three continuations.
In the moving branch the next recursive call is made only after the
new physical state has been installed. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace Rank2.OnlineLoop
open Online Forest Forest.Epoch Forest.Epoch.Loop UniformForest UniformForest.Interior
open OnlinePhase
variable {d m n p c t q v w b k : ℕ} {f : Rates} {T : Assets f d m p} {j : Design m n p}
open OnlineSchedule OnlineAssets
variable {s : Lane m p} {N : ℕ} {A : Wire}

open Movement

theorem threshold_le (h : 16*threshold m c t ≤ N) : threshold m c t ≤ N :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans h

theorem gain_cost (m t b : ℕ) : 1+1 ≤ tailFee m t b := by
  unfold tailFee
  omega

@[noinline,nospecialize] def choose (s₀ : Settles) (z₀ : Updates)
    (f : Guard Rates) (T : Guard (Assets f.spec d m p)) (j : Guard (Design m n p))
    (v : Program T.spec c t) (z : Blueprint f.spec j.spec c t)
    (g : Guest m p) (hi : g.lane.spec.delay ≤ j.spec.block)
    (hN : threshold m c t ≤ N) (u : ℕ) (hu : u = settlementFee m t)
    (J : Guard (Tail d n m p)) (h : Next J.spec N b) (o : Decision g.lane.spec) :
    FF' (Loop.decideNext (Registers.access g.lane.spec d n) T.spec j.spec hi J.spec o.view)
      (Option.map State.model) N (tailFee m t b) := by
  cases o with
  | gain =>
    exact (FF'.send (A:=Both (g.lane.spec.wire d n) (Point m)) (V:=End (m:=m) (p:=p) n)
      (view:=Option.map State.model) (c:=N) none EC.snd).pad (gain_cost m t b)
  | done =>
    exact rest T.spec g.card z hi hN J.spec b
  | move x =>
    exact moved s₀ z₀ f T j v z g x hi hN u hu J h

/-- Isolate polymorphic address handlers at their runtime arity. This
prevents the compiler from closing over the logical handler when
changing overhead estimates. -/
@[noinline,nospecialize] def resizedPart {a : ℕ}
    (g : Guard (Meso.Delay.Handler m n p a)) (v : OnlineDelay.Access g.spec c t)
    (h : c ≤ k)
    (l : ℕ) (I J : Type) [Fintype I] [Fintype J] [Address I] [Address J]
    [Listing I] [Listing J] (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (e : I → Line m) (f : J → Line m) :
    EC (g.spec.part l I J e f) k t :=
  (v.part l I J hi hj e f).mono h le_rfl

@[noinline,nospecialize] def resizedLeft {a : ℕ}
    (g : Guard (Meso.Delay.Handler m n p a)) (v : OnlineDelay.Access g.spec c t)
    (h : c ≤ k)
    (I : Type) [Fintype I] [Address I] [Listing I] (hi : Listing.fee I ≤ 32)
    (e : I → Line m) :
    EC (g.spec.left I e) k t :=
  (v.left I hi e).mono h le_rfl

@[noinline,nospecialize] def resizedRight {a : ℕ}
    (g : Guard (Meso.Delay.Handler m n p a)) (v : OnlineDelay.Access g.spec c t)
    (h : c ≤ k)
    (I : Type) [Fintype I] [Address I] [Listing I] (hi : Listing.fee I ≤ 32)
    (e : I → Fin p) :
    EC (g.spec.right I e) k t :=
  (v.right I hi e).mono h le_rfl

@[noinline,nospecialize] def resizedCore {a : ℕ}
    (g : Guard (Meso.Delay.Handler m n p a)) (v : OnlineDelay.Access g.spec c t)
    (h : c ≤ k)
    (I : Type) [Fintype I] [Address I] [Listing I] (hi : Listing.fee I ≤ 32)
    (e : I → Line m) :
    EC (g.spec.core I e) k t :=
  (v.core I hi e).mono h le_rfl

@[noinline,nospecialize] def wider {a : ℕ}
    (g : Guard (Meso.Delay.Handler m n p a)) (v : OnlineDelay.Access g.spec c t)
    (h : c ≤ k) : OnlineDelay.Access g.spec k t where
  center := v.center.mono h le_rfl
  base := ⟨fun i => (v.base.slot i).mono h le_rfl,v.base.room.trans h⟩
  display := ⟨fun r x h' => (v.display.atMask r x h').mono h le_rfl⟩
  left I _ _ _ hi e := resizedLeft g v h I hi e
  core I _ _ _ hi e := resizedCore g v h I hi e
  right I _ _ _ hi e := resizedRight g v h I hi e
  part l I J _ _ _ _ _ _ hi hj e u := resizedPart g v h l I J hi hj e u
  shift s' σ := (v.shift s' σ).mono h le_rfl

@[noinline,nospecialize] def adjustPlan
    (f : Guard Rates) (j : Guard (Design m n p))
    (z : Blueprint f.spec j.spec c t) (h : c ≤ k) :
    Blueprint f.spec j.spec k t :=
  { z with
    access := fun a ha => Guard.call
      (P:=fun v => OnlineDelay.Access v c t → OnlineDelay.Access v k t)
      (fun g v => wider g v h) (f.spec.device j.spec a ha) (z.access a ha)
    full := fun l a hl ha => (z.full l a hl ha).mono h le_rfl }

@[noinline,nospecialize] def survey
    (f : Guard Rates) (T : Guard (Assets f.spec d m p)) (j : Guard (Design m n p)) (g : Guest m p)
    (v : Program T.spec c t) (z : Blueprint f.spec j.spec c t) (hi : g.lane.spec.delay ≤ j.spec.block)
    (u : ℕ) (hu : u = threshold m c t) (hN : 16*threshold m c t ≤ N) :
    FF' (Outcome.pass j.spec T.spec (Registers.access g.lane.spec d n) (f.spec.device j.spec _ hi))
      Decision.view N (passFee m t 16) := by
    have hc : c ≤ u := (ranges m c t).1.trans hu.ge
    have hl : 160 ≤ u := (ranges m c t).2.2.trans hu.ge
    have he : Enough m 16 t 144 u N := hu.symm ▸ sufficient hN
    exact observe f T j g (v.mono hc le_rfl) (adjustPlan f j z hc) hi hl he

@[macro_inline] def bodyRaw (s₀ : Settles) (z₀ : Updates)
    (f : Guard Rates) (T : Guard (Assets f.spec d m p)) (j : Guard (Design m n p))
    (v : Program T.spec c t) (z : Blueprint f.spec j.spec c t)
    (hn : factor c t*span m ≤ N) (J : Guard (Tail d n m p))
    (b : ℕ) (h : Next J.spec N b) (g : Guest m p) :
    FF' (Loop.pass g.lane.spec T.spec j.spec J.spec) (Option.map State.model)
      N (factor c t*per m+b) := by
  let u := rating m c t
  have hu := rating_ok m c t
  have hN := OnlineLoop.room hn
  apply FF'.pad _ (passRoom m c t b)
  apply FF'.charge u (b:=1024*(m+1)) ⟨hu.work,rfl⟩
  if hi : g.card.depth ≤ z.block then
    have he : g.lane.spec.delay ≤ j.spec.block :=
      g.card.held.ge.trans (hi.trans z.hblock.le)
    rw [Loop.pass,dite_eq_left he]
    apply FF'.bind (survey f T j g v z he u.val.1 hu.val.1 hN).retain
    exact choose s₀ z₀ f T j v z g he (threshold_le hN) u.val.2 hu.val.2 J h
  else
    have he : ¬ g.lane.spec.delay ≤ j.spec.block :=
      fun ht => hi (g.card.held.le.trans (ht.trans z.hblock.ge))
    rw [Loop.pass,dite_eq_right he]
    exact FF'.fail.pad (by omega)

@[noinline,nospecialize] def bodyRun (s₀ : Settles) (z₀ : Updates)
    (f : Guard Rates) (T : Guard (Assets f.spec d m p)) (j : Guard (Design m n p))
    (v : Program T.spec c t) (z : Blueprint f.spec j.spec c t)
    (hn : factor c t*span m ≤ N) (J : Guard (Tail d n m p))
    (b : ℕ) (h : Next J.spec N b) (g : Guest m p)
    {K : Type} [Field K] [DecidableEq K]
    (hgt : K → ℕ) (v' : Storage (g.lane.spec.wire d n) K) :=
  (bodyRaw s₀ z₀ f T j v z hn J b h g).run hgt v'

@[noinline,nospecialize] def body (s₀ : Settles) (z₀ : Updates)
    (f : Guard Rates) (T : Guard (Assets f.spec d m p)) (j : Guard (Design m n p))
    (v : Program T.spec c t) (z : Blueprint f.spec j.spec c t)
    (hn : factor c t*span m ≤ N) (J : Guard (Tail d n m p))
    (b : ℕ) (h : Next J.spec N b) (g : Guest m p) :
    FF' (Loop.pass g.lane.spec T.spec j.spec J.spec) (Option.map State.model)
      N (factor c t*per m+b) where
  run hgt w := bodyRun s₀ z₀ f T j v z hn J b h g hgt w
  ok := fun hgt _ _ hx => (bodyRaw s₀ z₀ f T j v z hn J b h g).ok hgt hx
  same := fun hgt g' y => (bodyRaw s₀ z₀ f T j v z hn J b h g).same hgt g' y

@[noinline,nospecialize] def gives (s₀ : Settles) (z₀ : Updates) : Gives c t (factor c t) :=
  fun _ _ _ _ f T j v z _ hn => body s₀ z₀ f T j v z hn

theorem given (s₀ : Settles) (z₀ : Updates) : Given :=
  fun c t => ⟨factor c t,⟨gives s₀ z₀⟩⟩

end Rank2.OnlineLoop
