import FastLDMI.Global.Grid.Pick

/-! # Initial distance at one vertex, computed by summing lengths -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Spans
open Numeric Numeric.Entry Distance Arbor Pulse
noncomputable section
variable {T W I K : Type} [DecidableEq W]
  {B : Numeric.Tree T W} {e f r u v w : W} {D : MatrixD (Axes T I) W}
  {seen : W → Bool} {n : ℕ} {S : Initial T W I K}

abbrev State (T I W : Type) := (W → Bool) × MatrixD (Axes T I) W

def atSite (S : Initial T W I K) (i : Axes T I) :=
  Pulse.view i (Pulse.read S.tree.pos)
    (fun j => Pulse.view j (Pulse.read S.site) (Pulse.read S.site))

theorem atSite_val (S : Initial T W I K) (i : Axes T I) :
    (atSite S i).val = S.tree.place S.site i := by rcases i with _|(_|_) <;> rfl

theorem atSite_time (S : Initial T W I K) (i : Axes T I) :
    (atSite S i).time ≤ 9 := by
  rcases i with _|(_|_)
  · exact show 6 ≤ 9 from by decide
  all_goals exact le_rfl

def doubleLength (B : Numeric.Tree T W) (e : W) := do
  let w ← Pulse.read B.len e
  plus w w

theorem doubleLength_val (B : Numeric.Tree T W) (e : W) :
    (doubleLength B e).val = (twice B).len e := by
  change B.len e+B.len e = 2*B.len e
  rw [two_mul]

def separates (B : Numeric.Tree T W) (e r u : W) := do
  let p ← Pulse.read B.side e
  let x ← Pulse.read p r
  let y ← Pulse.read p u
  Pulse.xor x y

theorem separates_val (B : Numeric.Tree T W) (e r u : W) :
    (separates B e r u).val = true ↔ B.split e r u := by
  change decide (B.side e r ≠ B.side e u) = true ↔ _
  exact decide_eq_true_iff

def part (B : Numeric.Tree T W) (r u e : W) := do
  let d ← separates B e r u
  test d (fun _ => doubleLength B e) (fun _ => ref 0)

theorem part_le (B : Numeric.Tree T W) (r u e : W) :
    (part B r u e).time ≤ 25 := by
  rw [part,bind_time,test_time]
  split
  · exact le_rfl
  · exact show 19 ≤ 25 from by decide

def initialRow (a : Axis W) (S : Initial T W I K) (r : W) (i : Axes T I) := do
  let u ← atSite S i
  let d ← sumOn a S.tree.edges (part S.tree u r)
  tab a (fun _ => ref d)

theorem initialRow_val (a : Axis W) (S : Initial T W I K) (r : W) (i : Axes T I) (j : W) :
    (initialRow a S r i).val j = Mount.distances S i r := by
  simp only [initialRow,bind_val,atSite_val,sumOn_val,part,test_val,
    separates_val,doubleLength_val,tab_val,ref_val]
  rfl

theorem initialRow_le (a : Axis W) (S : Initial T W I K) (r : W) (i : Axes T I) :
    (initialRow a S r i).time ≤ 18+a.len*46 := by
  have t := atSite_time S i
  have q := sumOn_le a S.tree.edges (part_le S.tree (atSite S i).val r)
  have b (n : ℕ) := tab_le (p:=fun _ => ref n) (n:=1) a (fun _ => le_rfl)
  rw [initialRow,bind_time,bind_time]
  exact (Nat.add_le_add (Nat.add_le_add_right t _)
    (Nat.add_le_add (Nat.add_le_add_right q _) (b _))).trans (by omega)

def init (a : Axis W) (b : Axis (Axes T I)) (S : Initial T W I K) (i : T) := do
  let r ← Pulse.read S.tree.pos i
  let s ← tab a fun v => Pulse.equal a v r
  let D ← tab b (initialRow a S r)
  Pulse.join s D

structure Reached (S : Initial T W I K) (r : W) (x : State T I W) : Prop where
  root : x.1 r = true
  exact : ∀ i v, x.1 v = true → x.2 i v = Mount.distances S i v

theorem initial_reached (a : Axis W) (b : Axis (Axes T I)) (S : Initial T W I K) (i : T) :
    Reached S (S.tree.pos i) (init a b S i).val := by
  constructor
  · change decide (S.tree.pos i = S.tree.pos i) = true
    simp
  intro j v e
  have h : v = S.tree.pos i := of_decide_eq_true e
  subst v
  exact initialRow_val a S (S.tree.pos i) j (S.tree.pos i)

theorem init_time (a : Axis W) (b : Axis (Axes T I)) (S : Initial T W I K) (i : T) :
    (init a b S i).time ≤ 18+a.len*7+b.len*(22+a.len*46) := by
  have q := tab_le b (initialRow_le a S (S.tree.pos i))
  have u := tab_le (p:=fun v => Pulse.equal a v (S.tree.pos i)) a (n:=3) (fun _ => le_rfl)
  simp only [init,bind_time,bind_val,Pulse.read,Pulse.join]
  simp only [show 18+a.len*46+4 = 22+a.len*46 from by omega] at q
  omega

end
end FastLDMI.Global.Spans
