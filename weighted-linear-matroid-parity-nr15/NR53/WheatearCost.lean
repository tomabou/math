import NR53.CurlewResume
import NR53.StretchInspect
import NR53.SkylarkFixed
import NR53.PetrelLazyBatch

/-! A stamp is a specification of rates and prices. Its fields are queried individually from the current directory, including at addresses outside the live width. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}
open Reserve.Strand
variable {π₆ : Alarm.Plan} {r₁ s₁ : Mem F} {u₆ : Shears F}
  {v₈ : Continuation F} {b₅ : Reserve.Shelf} {z₆ : Finset (Fin n)}
open Pulse.Journal EchoCheck
variable {c₇ : PriceIndex} {p₇ : PriceClock} {ζ₇ : Held.Frame F} {σ₇ : Stream.Stamp}
  {I : Type*} {T : I → ℝ}

def sampledMotion (a : PriceIndex) (n : ℕ) : Motion :=
  tab (false,0) n (fun i => (decide (groupSlope a (a.1.1 i) = 1),axisSlope a i))

theorem sampled_exact (g : CountsFor w c₇) :
    sampledMotion c₇ n = tap (contact x) x.1.1.1.1.1.1 := by
  rw [w.state.root.data.length]
  funext i
  by_cases h : i < n
  · let j : Fin n := ⟨i,h⟩
    rw [sampledMotion,tap,tab_in _ _ h,tab_in _ _ h]
    refine Prod.ext ?_ ((g.velocity j).trans (w.view.speed j).symm)
    change decide (groupSlope c₇ (c₇.1.1 j.val) = 1) = wideAt (contact x) j.val
    rw [g.1.key,g.slope]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff]
    refine Iff.trans ?_ (w.grows_iff j).symm
    by_cases t : w.guide.stage.level j = 1
    · norm_num [t]
    by_cases y : w.guide.stage.level j = 2 <;> simp [t,y]
  rw [sampledMotion,tap,tab_out _ _ (le_of_not_gt h),tab_out _ _ (le_of_not_gt h)]

abbrev Facing (F : Type) := (ℕ × ℕ) × ℤ × Continuation F

def faceOf (p : Facing F) : Stream.Stamp :=
  let a := scopeOf p.2.2
  (p.1,(a.1.1,a.1.1),sampledMotion a p.1.1,p.2.1,
    readQuote a p.2.2.2.2.2.2.1,0)

def facing (x : Cabinet F) (s : Continuation F) : Facing F :=
  (x.1.1.1.1.1,x.1.1.2.1,s)

theorem Carries.faces (a : Carries w level₀ base₀ ρ₀ T₀ v₇) :
    Stream.Represents (faceOf (facing x v₇)) x := by
  have z : (scopeOf v₇).1.1 = Stream.pins (Stream.before x) := by
    funext k
    by_cases h : k < n
    · let i : Fin n := ⟨k,h⟩
      exact (a.counts.1.key i).trans
        (SparseUpdate.pin (σ:=Stream.beginAt x) w (Stream.initially x) i).symm
    refine (a.regime.1.outside k (le_of_not_gt h)).trans ?_
    exact (tab_out 0 (pinAt x.1.1.1.1 (contact x))
      (w.state.root.data.length.le.trans (le_of_not_gt h))).symm
  refine ⟨rfl,z,?_,?_,by simp [faceOf,Stream.origin,facing],?_⟩
  · intro k h
    let i : Fin n := ⟨k,h.trans_eq w.state.root.data.length⟩
    let : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
    exact (congrFun z k).trans (follows_pin (powered w.state) i)
  · change sampledMotion (scopeOf v₇) x.1.1.1.1.1.1 = tap (contact x) x.1.1.1.1.1.1
    exact (congrArg (sampledMotion (scopeOf v₇)) w.state.root.data.length).trans
      (sampled_exact a.counts)
  intro k h
  simp only [faceOf,facing,Stream.price,Nat.cast_zero,zero_mul,add_zero]
  exact a.prices ⟨k,h.trans_eq w.state.root.data.length⟩

/-! Point reads of the motion and price stay constant time after advancing the clock. The search pays a frame read and a sparse system operation for each equation. -/
theorem fixed_sampled {p : X → PriceIndex} {b i : X → ℕ}
    (a : Fixed F p) (k : Fixed F b) (l : Fixed F i) :
    Fixed F (fun x => sampledMotion (p x) (b x) (i x)) := by
  have q := (fixed_groupSlope a (a.fst.fst.get l)).sameInt (.int 1)
  exact (l.lt k).by_test (q.pair (fixed_axisSlope a l)) ((Fixed.bit false).pair (.int 0))

theorem fixed_scopeOf {v : X → Continuation F} (p : Fixed F v) :
    Fixed F (fun x => scopeOf (v x)) :=
  p.snd.fst.fst.fst.pair p.fst.fst

theorem face_access {p : X → Facing F} {t : X → ℕ} (a : Fixed F p) (b : Fixed F t) :
    Stream.ByIndex.Access F (fun x => Stream.addTime (faceOf (p x)) (t x)) := by
  have d := fixed_scopeOf a.snd.snd
  have u := Fixed.var (F:=F) (X:=X × ℕ)
  have g := u.fst.seq a
  have s := fixed_scopeOf g.snd.snd
  have l := fixed_sampled s g.fst.fst u.snd
  refine ⟨a.fst,d.fst.fst,d.fst.fst,a.snd.fst.minus ((Fixed.num 0).inc b).asInt,l,?_⟩
  have r := fixed_readQuote s g.snd.snd.snd.snd.snd.snd.fst u.snd
  exact r.plus (((Fixed.num 0).inc (u.fst.seq b)).scale l.snd)

abbrev Spot (F : Type) := (Facing F × ℕ) × Held.Frame F × Alarm.Record

def checkSpot (z : Spot F) :=
  Stream.inspect (Stream.addTime (faceOf z.1.1) z.1.2) (Held.view z.2.1) z.2.2

def spot (x : Cabinet F) (s : Continuation F) (f : Held.Frame F) (d : Alarm.Record) : Spot F :=
  ((facing x s,elapsed x),f,d)

theorem check_eq (a : Carries w level₀ base₀ ρ₀ T₀ v₇)
    (v : Between (armed x) (Held.view ζ₇)) (q : EchoCheck.closed (climb x) = true) :
    checkSpot (spot x v₇ ζ₇ d₈) = Look.corrections x d₈ :=
  a.faces.observed v (w.state.root.data.bound.trans_eq w.state.root.data.length.symm) q

def spotCost (z : Spot F) (cap : ℕ) := Stream.bill z.1.1.1.1 cap z.2.2

set_option maxHeartbeats 1200000 in
theorem check_cost (z : I → Spot F) (cap : I → ℕ)
    (s : ∀ i, Held.Stored (z i).2.1 (cap i))
    (l : ∀ i, (z i).1.1.1.2 < (z i).2.1.1.1)
    (u : ∀ i, (z i).1.1.1.1 < (z i).2.1.1.2)
    (a : ∀ i, (z i).1.1.1.2 ≤ (z i).1.1.1.1) :
    Paid F z (fun i => checkSpot (z i)) (fun i => (spotCost (z i) (cap i):ℝ)) :=
  Stream.ByIndex.indexed_paid_frame (x:=z) (cap:=cap)
    (p:=fun y => Stream.addTime (faceOf y.1.1) y.1.2) (f:=fun y => y.2.1) (d:=fun y => y.2.2)
    (face_access Fixed.left.fst Fixed.left.snd) Fixed.right.snd Fixed.right.fst s l u a

end NR53.Front.Look.ScanEnv
