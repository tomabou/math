import Rank2.Forest.BadgeGain

/-! Exterior requests use the old or fresh named probe directly. No
resolvent is computed for any unbounded support here. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Badge
open Internal Circuit Duo Micro Transfer Code Run
open scoped Classical

variable {m p d w h : ℕ} {K : Type} [Field K] {A : Wire}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K} {D B : Support m}
    {e : Badge m p} {P : Board m p K} {g : Gauge K} {x : A K}
    {q : Reader A (Key m (Channel p) Unit)} {r : Bank A Unit (Line m)}
    {Z : Code A (Point d)} {z : Fin d → K} {hd : 15 ≤ d}
    {T : Tree B} {π : Left m K} {i j : Line m}

structure Exposed (D : Support m) (T : Tree B) (P : Board m p K)
    (hd : 15 ≤ d) (z : Fin d → K) (e : Badge m p) (f : Face m) : Prop where
  onTree : f.On T
  active : D f.i = true
  other : D f.j = true
  success : Request.Success hd z P (Face.request Board.live e.c f)

def expose (hd : 15 ≤ d) (Z : Code A (Point d)) (q : Reader A (Key m (Channel p) Unit))
    (T : Tree B) (e : Badge m p) :=
  Flow.choose (fun u => attempt hd Z q (Face.request Board.live e.c u))
    (side T e.i e.j ++ side T e.j e.i)

theorem triggers (hd : 15 ≤ d) (hz : Function.Injective z)
    (hl : Live D (R*v)) (hi : Inside B D) (ho : T.Oriented C (R*v))
    (hs : Screen B C (R*v) R) (hp : π * mask B K = π) (hv : π*(R*v) = 0)
    (he : e.Valid D (Board.place C R v u) (outsideRow π C B)) :
    ∃ y : K, Trigger T (probe (Board.place C R v u) Board.live +
      y • probe (Board.place C R v u) e.c) C e.i e.j 0 := by
  have ht := he.bad 0
  rw [Board.mixture] at ht
  exact facing_table hd hz Board.current (Board.mixture C R v u e.c)
    (fun _ hj => hl _ (hi _ hj)) ho (hl _ he.1) (hl _ he.2.1)
    hp hv hs.1 (fun _ h => hs.no_self h) ht

variable [DecidableEq K]

theorem exposes (hd : 15 ≤ d)
    (hq : Supplies g q x (Board.place C R v u).read w h)
    (hZ : Cost g Z x z 0 h) (hz : Function.Injective z) (hw : 2 ≤ w) (hh : 2 ≤ h)
    (hl : Live D (R*v)) (hi : Inside B D) (ho : T.Oriented C (R*v))
    (hs : Screen B C (R*v) R) (hp : π * mask B K = π) (hv : π*(R*v) = 0)
    (he : e.Valid D (Board.place C R v u) (outsideRow π C B)) :
    Selects g (e.expose hd Z q T) x
      (Exposed D T (Board.place C R v u) hd z e)
      (facingW w (count B)) (facingH h) := by
  obtain ⟨_,ht⟩ := triggers hd hz hl hi ho hs hp hv he
  have hb : (side T e.i e.j ++ side T e.j e.i).length ≤ 10800*count B := by
    rw [List.length_append]
    have := side_length T e.i e.j
    have := side_length T e.j e.i
    omega
  have hu (u : Face m) : (Face.request (T := Unit) Board.live e.c u).rule.weight ≤ 648 :=
    outward_weight _
  have hf : ∀ i, pairMask e.i e.j i = true → D i = true := by
    intro i hi
    rcases pair_cases hi with rfl|rfl
    · exact he.1
    · exact he.2.1
  refine ((Selects.pick (fun f => Request.Success hd z (Board.place C R v u)
    (Face.request Board.live e.c f)) (fun f _ => attempt_ok hd hq hZ hw hh (hu f))
    (at_faces hd hz ht)).change ?_).weaken (Nat.mul_le_mul_right _ hb) le_rfl
  rintro f ⟨hf',he'⟩
  obtain ⟨ho',hi',hj'⟩ := on_faces hf'
  exact ⟨ho',hf _ hi',hf _ hj',he'⟩

theorem faces (hd : 15 ≤ d)
    (hq : Supplies g q x (Board.place C R v u).read w h)
    (hZ : Cost g Z x z 0 h) (hz : Function.Injective z) (hw : 2 ≤ w) (hh : 2 ≤ h)
    (hl : Live D (R*v)) (hi : Inside B D) (ho : T.Oriented C (R*v))
    (hs : Screen B C (R*v) R) (hp : B i.1 = true) (hb : B j.1 = true)
    (a : Probe p K)
    (he : e.Valid D (Board.place C R v u) (outsideRow (detector (R*a) i j) C B)) :
    Selects g (e.expose hd Z q T) x
      (Exposed D T (Board.place C R v u) hd z e)
      (facingW w (count B)) (facingH h) :=
  exposes hd hq hZ hz hw hh hl hi ho hs (detector_mem _ hp hb)
    (detector_kill (hs.1.coherent a) hp hb) he

end Rank2.Forest.Badge
