import FastLDMI.Execution.Control.Zone

/-! Both the initial zone decision and the later stay decision use only scalar lengths. Thresholds are compared to the floor returned by the first scan. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v D N R L M Q : ℕ}

theorem make_safe (p : 0 < n) (sq : M^2 ≤ 4*n) (s : t ≤ n)
    (hb : 512*n ≤ b) (ht : n*(n*n) ≤ b) (hq : Q ≤ b) :
    Safe b (Prog.makeZone n) (n,M,Q,t) := by
  let x : Prog.ZoneArgs := (n,M,Q,t)
  let T := Zone.doubling n t
  let y := (x,T)
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) M
  have hm : M ≤ b := by omega
  have hu : 128 ≤ b := by omega
  have ha : 128*M ≤ b := by omega
  have hk : t ≤ b := by omega
  have w := (Safe.right (b:=b) (z:=x)).snd.snd
  have m := (Safe.right (b:=b) (z:=x)).fst
  have act := ((Safe.low (h:=by decide) hu).times m hu hm ha).lt w ha hk
  have u := floor_safe p (show 2*n ≤ b by omega) w s
  have pos : 0 < T := by unfold T;rw [Zone.doubling_eq s];exact Zone.floor_pos t
  have l : T ≤ n := floor_upper p s
  have r : T ≤ b := by omega
  apply Safe.bind u
  apply Safe.pair Safe.right
  apply Safe.pair (Safe.lift (z:=y) act)
  apply Safe.branch
  · exact ((Safe.low hu).times (Safe.lift m) hu hm ha).lt (Safe.lift w) ha hk
  · exact fun _ => (Safe.low (by omega)).some
  intro _
  apply Safe.branch
  · exact (Safe.lift Safe.right.snd.fst).le Safe.right hq r
  · exact fun _ => (span_safe p ht (Safe.lift Safe.left) le_rfl Safe.right pos l).some
  · exact fun _ => Safe.none

theorem stay_safe (p : 0 < n) (sq : M^2 ≤ 4*n) (s : t ≤ n) (su : u ≤ n)
    {z : Zone} (h : z.1 ≤ n) (hb : 512*n ≤ b) :
    Safe b Prog.checkZone (z,M,t,u) := by
  let x : Prog.StayArgs := (z,M,t,u)
  have := Nat.le_self_pow (by decide : 2 ≠ 0) M
  have a : 63 ≤ b := by omega
  have k : 64 ≤ b := by omega
  have c : 128 ≤ b := by omega
  have d : t ≤ b := by omega
  have e : u ≤ b := by omega
  have f : M ≤ b := by omega
  have g : z.1 ≤ b := by omega
  have l : 63*t ≤ b := by omega
  have r : 64*u ≤ b := by omega
  have w : 128*M ≤ b := by omega
  have y := (Safe.right (z:=x) (b:=b)).snd.snd
  apply Safe.both
  · exact ((Safe.low a).times Safe.right.snd.fst a d l).le
      ((Safe.low k).times y k e r) l r
  apply Safe.both (Safe.left.fst.le y g e)
  exact Safe.either (Safe.left.snd.fst.boolEq Safe.flag)
    (((Safe.low c).times Safe.right.fst c f w).lt y w e)

end FastLDMI.Steps.Arithmetic
