import Rank2.Internal.Initial

/-! One directed search from the prescribed partner. Restrict the
targets to all leaves other than the current designated site. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Panel
open Cut Frag BoolMM

variable {m d w h b : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {X : D K} {W : Cells m K} {V : Set (Fin m)} {z : Fin d → K}
    {P : Code D (Data d m)} {v : Fin m} {s : Names m} {S : Code D (Plan.Sites m)}

def route (W : Cells m K) (V : Set (Fin m)) (s : Names m) (r : Key) (i j : Fin m) :=
  j ∈ V ∧ j ≠ s r.1 ∧ oriented W s r i j

omit [DecidableEq K] in
theorem route_spread (hd : Draft W V s) (hp : Prime W V) (r : Key) :
    Spread (route W V s r) (V \ {s r.1}) := by
  have hh := hp.points (hd.sub r.1)
  have he : Spread (oriented W s r) (V \ {s r.1}) := by
    rw [oriented]
    split
    · exact hh
    · exact hh.transpose
  intro U hu hne hs
  exact he U hu hne (fun i hi j hj hj' => hs _ hi _ hj ⟨hj.1,hj.2,hj'⟩)

omit [DecidableEq K] [Field K] in
theorem route_zone (W : Cells m K) (V : Set (Fin m)) (s : Names m) (r : Key) :
    Zone (route W V s r) (V \ {s r.1}) :=
  fun _ _ _ ht => ⟨ht.1,ht.2.1⟩

def partner (S : Code D (Plan.Sites m)) (r : Tag) :=
  if r = 2 then S.atIdx 3 else
  Code.cond (.seq (.pair (S.atIdx r) (S.atIdx 0)) (Bridge.Scene.same m)) (S.atIdx 1) (S.atIdx 0)

def leading (P : Code D (Data d m)) (S : Code D (Plan.Sites m))
    (r : Key) (i j : Fin m) :=
  let a := S.atIdx r.1
  let x := if r.2 then i else j
  let y := if r.2 then j else i
  opposite (Reads.check (reader P) (.inr 3) a (.addr y) (.addr x) (.addr y))

def routeF (P : Code D (Data d m)) (S : Code D (Plan.Sites m)) (r : Key) (i j : Fin m) :=
  both (there P j)
    (both (opposite (.seq (.pair (.addr j) (S.atIdx r.1)) (Bridge.Scene.same m)))
      (leading P S r i j))

def schedule (P : Code D (Data d m)) (S : Code D (Plan.Sites m)) (r : Key) :=
  Code.seq (.pair (partner S r.1) (Scout.table (routeF P S r))) (Ride.build m)

def scheduleW (m : ℕ) := 19 + Scout.tableW m time + Ride.traceW m m

variable (hs : Cost g S X s 0 0)
include hs

theorem partner_ok (r : Tag) :
    Cost g (partner S r) X (mate s r) 19 12 := by
  rw [partner,mate]
  by_cases hr : r = 2
  · simp only [hr,ite_true]
    exact (hs.get 3).weaken (by decide) (by decide)
  simp only [hr,ite_false]
  have he := Tests.equal (hs.get r) (hs.get 0)
  by_cases ht : s r = s 0
  · rw [ite_eq_left ht]
    exact he.pos ht (hs.get 1)
  · rw [ite_eq_right ht]
    exact he.neg ht (hs.get 0)

namespace View
variable (hv : View g b h P X z V v W)
include hv

theorem leading_ok (r : Key) (i j : Fin m) :
    Tests g (leading P S r i j) X (oriented W s r i j) (fee+2) (Reads.high h) := by
  have ha : At g (S.atIdx r.1) X (s r.1) := (hs.get _).weaken (by decide) le_rfl
  rcases r with ⟨r,_|_⟩
  · exact (Reads.twins hv.reads ha (at_const ..) (at_const ..)).opposite
  · exact (Reads.twins hv.reads ha (at_const ..) (at_const ..)).opposite

theorem route_ok (r : Key) :
    Scout.Rules g (routeF P S r) X (route W V s r) time (peak h) :=
  fun i j => ((hv.at_ok j).both ((Tests.equal (Cost.addr g X j) (hs.get r.1)).opposite.both
    (hv.leading_ok hs r i j))).weaken (by unfold time; omega) (by unfold peak; omega)

theorem schedule_ok (hd : Draft W V s) (hp : Prime W V) (r : Key) :
    ∃ a c, Tour (oriented W s r) (V \ {s r.1}) (mate s r.1) a c ∧
      Cost g (schedule P S r) X (a,c) (scheduleW m) (peak h) := by
  obtain ⟨a,c,ht,he⟩ :=
    Ride.build_ok g (hd.partner r.1) (route_zone W V s r) (route_spread hd hp r)
  exact ⟨a,c,ht.change (fun _ hh => hh.2.2),
    (((partner_ok hs r.1).pair (hv.route_ok hs r).table).seq he).weaken le_rfl
      (by unfold peak; omega)⟩

end View
end Rank2.Internal.Star.Panel
