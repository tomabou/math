import Rank2.OnlineStrips.Stage

/-! Fully evaluated curtain interpreter with the entire old source
program hidden by a proof-only input. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 32768

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

variable [Fintype I] {s : Curtain Y e}
open Frame Canvas

open scoped Classical
variable [Fintype J] [Address J] [Listing J]
    {v : Code A s.wire}
    {left : Bank A (Line m) J} {right : Bank A J (Line m)}
    {core : Bank A (Line m) (Line m)}

variable [Fintype T] [Address I] [Address T] [Listing T] [Listing I]
    [DecidableEq I] [DecidableEq T] [Numbered T] [Ranked T]
    {r : Renovate Y Z e q} {y : Bank A I (Line m)}
    {u : Bank A (I ⊕ T) (Line m)}

structure Scenario (A : Wire) (m p : ℕ) (I T J : Type) [Fintype I] where
  Y : Memory m p
  Z : Memory m p
  e : I → Line m
  q : T → Line m
  plan : Renovate Y Z e q
  curtain : Curtain Y e
  cloth : Code A curtain.wire
  y : Bank A I (Line m)
  u : Bank A (I ⊕ T) (Line m)
  left : Bank A (Line m) J
  right : Bank A J (Line m)
  core : Bank A (Line m) (Line m)

variable (g : Guard (Scenario A m p I T J))

abbrev Inputs (g : Guard (Scenario A m p I T J)) (c b : ℕ) :=
  Issue g.spec.plan g.spec.curtain g.spec.cloth g.spec.y g.spec.u
    g.spec.left g.spec.right g.spec.core c b


@[noinline,nospecialize] def gatherNow (z : Inputs g c b)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Storage A K) :=
  (z.service.grouped z.base z.extra).run h x

@[noinline,nospecialize] def gatherFrame (z : Inputs g c b) :
    FF' (g.spec.plan.applyAll (g.spec.curtain.frames g.spec.cloth) g.spec.y g.spec.u)
      (Group.value (e:=Sum.elim g.spec.e g.spec.q) A) (turns m c+1)
      (Delivery.groupFee m (Fintype.card (I ⊕ T))) where
  run h x := gatherNow g z h x
  ok := fun h _ _ hx => (z.service.grouped z.base z.extra).ok h hx
  same := fun h v x => (z.service.grouped z.base z.extra).same h v x

variable (t : Group g.spec.Z (Sum.elim g.spec.e g.spec.q))

@[noinline,nospecialize] def scatterNow (z : Inputs g c b)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ)
    (x : Storage (Both A (Group.value A t).wire) K) :=
  (z.repair.post t z.now z.cols).run h x

@[noinline,nospecialize] def scatterFrame (z : Inputs g c b) :
    FF' (expose (Group.value A t) g.spec.curtain g.spec.cloth g.spec.left g.spec.right
      g.spec.core) (resume (A:=A)) c (7+Packet.units m (Fintype.card (I ⊕ T))+1) where
  run h x := scatterNow g t z h x
  ok := fun h _ _ hx => (z.repair.post t z.now z.cols).ok h hx
  same := fun h v x => (z.repair.post t z.now z.cols).same h v x

@[macro_inline] def combined (z : Inputs g c b) :
    FF' (Curtain.renew true g.spec.curtain g.spec.cloth g.spec.plan g.spec.y g.spec.u
      g.spec.left g.spec.right g.spec.core) (resume (A:=A))
      (turns m c+1) (total m (Fintype.card (I ⊕ T))) := by
  have hc : c ≤ turns m c+1 := by unfold turns;omega
  have hf : Listing.fee (I ⊕ T) ≤ 40 := by
    change Listing.fee I + Listing.fee T + 1 ≤ _
    have := z.base
    have := z.extra
    omega
  unfold Curtain.renew
  rw [ite_eq_left rfl]
  exact FF'.after (reserveEC A m hf (by have := z.room;omega)) <|
    FF'.bind (q:=fun i => expose i g.spec.curtain g.spec.cloth g.spec.left
      g.spec.right g.spec.core) (gatherFrame g z).retain fun a =>
        (scatterFrame g a z).mono hc le_rfl

@[macro_inline] def single (z : Inputs g c b) :
    FF' (Curtain.renew true g.spec.curtain g.spec.cloth g.spec.plan g.spec.y g.spec.u
      g.spec.left g.spec.right g.spec.core)
      (resume (A:=A)) (fuel m c) 2048 := by
  have hp : Paid (Curtain.renew true g.spec.curtain g.spec.cloth g.spec.plan g.spec.y
      g.spec.u g.spec.left g.spec.right g.spec.core)
      (m*(Fintype.card (I ⊕ T)+1)) := by
    unfold Curtain.renew
    rw [ite_eq_left rfl]
    exact Paid.after (reserve_lower _ _) _
  -- Issuing the two finite ranges (new pivots and correction width)
  -- and reading their lengths is linear in m+1 in an epoch.
  let q := FF'.charge (Run.step () (512*(m+1))) ⟨le_rfl,rfl⟩ (combined g z)
  exact (absorb q hp (sufficient _ _ z.rows)).mono (sufficient_rate ..) le_rfl

@[macro_inline] def vacant :
    FF' (Curtain.renew false g.spec.curtain g.spec.cloth g.spec.plan g.spec.y g.spec.u
      g.spec.left g.spec.right g.spec.core)
      (resume (A:=A)) (fuel m c) 2048 := by
  have hc : 0 < fuel m c := by unfold fuel;omega
  unfold Curtain.renew
  rw [ite_eq_right Bool.false_ne_true]
  exact (FF'.send (view:=resume (A:=A) (Y:=g.spec.Z)
    (e:=Sum.elim g.spec.e g.spec.q))
    (V:=fun z : Curtain g.spec.Z (Sum.elim g.spec.e g.spec.q) => z.wire) none
    (EC.pair (EC.flag false hc) (EC.flag false hc))).mono le_rfl (by decide)

@[noinline,nospecialize] def runNow (z : Inputs g c b) (B : Bool)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Storage A K) :=
  if B then (single g z).run h x else (vacant (c:=c) g).run h x

@[noinline,nospecialize] def session (z : Inputs g c b) (B : Bool) :
    FF' (Curtain.renew B g.spec.curtain g.spec.cloth g.spec.plan g.spec.y g.spec.u
      g.spec.left g.spec.right g.spec.core)
      (resume (A:=A)) (fuel m c) 2048 where
  run h x := runNow g z B h x
  ok := by
    intro K _ _ N h x y hx
    cases B <;> simp only [runNow,Bool.false_eq_true,↓reduceIte]
    · exact (vacant (c:=c) g).ok h hx
    exact (single g z).ok h hx
  same := by
    intro K _ _ h v x
    cases B <;> simp only [runNow,Bool.false_eq_true,↓reduceIte]
    · exact (vacant (c:=c) g).same h v x
    exact (single g z).same h v x

@[macro_inline] def execute (t : Issue r s v y u left right core c b) (B : Bool) :
    FF' (Curtain.renew B s v r y u left right core)
      (resume (A:=A)) (fuel m c) 2048 :=
  Guard.call (P:=fun z : Scenario A m p I T J =>
    Issue z.plan z.curtain z.cloth z.y z.u z.left z.right z.core c b →
    FF' (Curtain.renew B z.curtain z.cloth z.plan z.y z.u z.left z.right z.core)
      (resume (A:=A)) (fuel m c) 2048)
    (fun g z => session g z B) ⟨Y,Z,e,q,r,s,v,y,u,left,right,core⟩ t
end Rank2.OnlineStrips
