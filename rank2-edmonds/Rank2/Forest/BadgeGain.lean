import Rank2.Forest.Badge
import Rank2.Forest.Requests

/-! The first and second tests only search the fixed two-site grid.
The first provides a certified increase in ordinary numerical rank. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Badge
open Internal Circuit Duo Micro Transfer Pencil Code Run
open scoped Classical

variable {m p d w h c t : ℕ} {K I : Type} [Field K] [DecidableEq K] {A : Wire}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K} {a : Left m K}
    {D : Support m} {e : Badge m p} {P : Board m p K} {g : Gauge K} {x : A K}
    {q : Reader A (Key m (Channel p) Unit)} {r : Bank A Unit (Line m)}
    {Z : Code A (Point d)} {z : Fin d → K} {hd : 15 ≤ d}
    {L : Matrix I (Line m) K} {i : I} {j : Line m} {X : Code A (Point m)}
    {y : Fin m → K}

def column (q : Reader A (Key m (Channel p) Unit)) (e : Badge m p) :
    Bank A (Line m) Unit := fun i _ => q (.terminal i e.c)

def improve (hd : 15 ≤ d) (Z : Code A (Point d)) (q : Reader A (Key m (Channel p) Unit))
    (r : Bank A Unit (Line m)) (e : Badge m p) :=
  Flow.choose (verify hd Z q r (e.column q) e.i e.j) choices

def improveW (w : ℕ) := 225*(verifyW w+1)

theorem improves (hd : 15 ≤ d) (hq : Supplies g q x P.read w h)
    (hZ : Cost g Z x z 0 h) (hz : Function.Injective z) (hw : 2 ≤ w) (hh : 2 ≤ h)
    (hr : Delivers g r x a w h) (he : e.Valid D P a) :
    Selects g (e.improve hd Z q r) x (raises hd z P.C a (probe P e.c) e.i e.j)
      (improveW w) (verifyH h) := by
  obtain ⟨k,hk⟩ := find_witness hd hz (he.bad 0)
  have hb : Delivers g (e.column q) x (probe P e.c) w h := fun _ _ => hq _
  rw [improveW,←choices_length]
  exact (Selects.pick (raises hd z P.C a (probe P e.c) e.i e.j)
    (fun k _ => verify_ok hd hq hZ hw hh hr hb _ _ k) ⟨k,in_choices k,hk⟩).change
      fun _ hu => hu.2

def gain (hd : 15 ≤ d) (Z : Code A (Point d)) (q : Reader A (Key m (Channel p) Unit))
    (r : Bank A Unit (Line m)) (X : Code A (Point m)) (e : Badge m p) :
    Flow A (fun _ : Unit => Point m) :=
  (e.improve hd Z q r).bind fun k => .fixed (position hd Z X e.i e.j k)

def Increased (C : Mid m K) (L : Matrix I (Line m) K) (R : EntryTable m p K)
    (y y' : Fin m → K) :=
  ∃ S, Resolves C (scales (y'-y)) S ∧ L*S*R ≠ 0

theorem gains (hd : 15 ≤ d) (hq : Supplies g q x (Board.place C R v u).read w h)
    (hZ : Cost g Z x z 0 c) (hz : Function.Injective z) (hw : 2 ≤ w) (hh : 2 ≤ h)
    (hc : c ≤ h) (hr : Delivers g r x (pickRow L i) w h)
    (he : e.Valid D (Board.place C R v u) (pickRow L i)) (hx : Cost g X x y 0 t) :
    Arrives g (e.gain hd Z q r X) x
      (fun _ y' => Stage.Bounded g (t+c+3) y' ∧ Increased C L R y y')
      (improveW w + m*7) (max (verifyH h) (t+c+3)) := by
  have hi := improves hd hq (hZ.weaken le_rfl hc) hz hw hh hr he
  refine Arrives.bind hi ?_
  rintro k _ ⟨⟨S,hS,hn⟩,rfl⟩
  rw [Board.mixture] at hn
  obtain ⟨j,hj⟩ := witness_entry hn
  exact Arrives.send (position_ok hd hZ hx _ _ _).run
    ⟨position_height hd hZ.low hx.low _ _ _,S,by rw [add_sub_cancel_left]; exact hS,
      fun he => hj (by rw [he]; rfl)⟩

def wake (hd : 15 ≤ d) (Z : Code A (Point d)) (q : Reader A (Key m (Channel p) Unit))
    (j : Line m) (e : Badge m p) :=
  Flow.choose (fun k => attempt hd Z q (awaken j e.c e.i e.j k)) choices

def wakeW (w : ℕ) := 225*(attemptW w 3+1)

theorem wakes (hd : 15 ≤ d) (hq : Supplies g q x P.read w h)
    (hZ : Cost g Z x z 0 h) (hz : Function.Injective z) (hw : 2 ≤ w) (hh : 2 ≤ h)
    (hj : P.R j e.c = 0) (he : e.Valid D P (pickRow P.C j)) :
    Selects g (e.wake hd Z q j) x
      (fun k => Request.Success hd z P (awaken j e.c e.i e.j k)) (wakeW w) (attemptH h 3) := by
  obtain ⟨k,hk⟩ := awakened hd hz hj (he.bad 0)
  rw [wakeW,←choices_length]
  exact (Selects.pick (fun k => Request.Success hd z P (awaken j e.c e.i e.j k))
    (fun a _ => attempt_ok hd hq hZ hw hh (u := awaken j e.c e.i e.j a) le_rfl)
    ⟨k,in_choices k,hk⟩).change fun _ hu => hu.2

end Rank2.Forest.Badge
