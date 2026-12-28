import GMP.Time.Search.Recorded

/-!
# Detecting the joint after a pair of visits

At every step before the longer arm runs out the two marked sets
are disjoint. At the decisive step the first common block is the only
one on both stacks. Thus either test can be executed first.
-/

namespace GMP.Search.Climb

open GMP.Cost GMP.Graphic UMP.HI Ordered.Input Names Track

def locate (z : ℕ × Track × Track) : Run ℕ :=
  Cost.bind (Cost.read z.2.1.marks z.2.2.last blank) fun b =>
  branch (Cost.eq b.1 z.1)
    (fun _ => ret z.2.2.last)
    (fun _ => Cost.bind (Cost.read z.2.2.marks z.2.1.last blank) fun a =>
      branch (Cost.eq a.1 z.1) (fun _ => ret z.2.1.last) (fun _ => ret 0))

theorem locate_checked : Expr Bit locate := by certify_cost

theorem locate_spec (e : ℕ) (p q : Track) :
    (locate (e,p,q)).1 =
      (if (p.mark q.last).1 = e then q.last else if (q.mark p.last).1 = e then p.last else 0)
    ∧ (locate (e,p,q)).2 ≤ 8 := by
  by_cases a : (p.marks[q.last]?.getD blank).1 = e <;>
    by_cases b : (q.marks[p.last]?.getD blank).1 = e <;>
      simp [locate,branch,Cost.bind,Cost.read,Cost.eq,ret,mark,a,b]

variable {n m : ℕ} {s : State (Node n m) Bit} {x y : Node n m} {f : Fork (Node n m)}
  {p q : Track} {e i : ℕ}

def common (s : State (Node n m) Bit) (f : Fork (Node n m)) := num (s.block f.left)

theorem Meet.left_name (h : Meet s x y f) :
    num (name s x (steps s f.high)) = common s f := by
  rw [name,steps,h.left.last,common]

theorem Meet.right_name (h : Meet s x y f) :
    num (name s y (steps s f.low)) = common s f :=
  (congrArg num h.equal.symm).trans h.left_name

theorem Meet.left_stamp (h : Meet s x y f) (a : Recorded s x p e i) (l : steps s f.high < i) :
    p.mark (common s f) = (e,steps s f.high,num f.left) := by
  refine (a.arm h.left l ?_).1
  intro j hj
  have miss := h.high j hj (steps s f.low)
  rw [← h.equal,name,name,steps,h.left.last] at miss
  exact miss

theorem Meet.right_stamp (h : Meet s x y f) (a : Recorded s y q e i) (l : steps s f.low < i) :
    q.mark (common s f) = (e,steps s f.low,num f.right) := by
  rw [common,h.joint]
  refine (a.arm h.right l ?_).1
  intro j hj
  have miss := h.low j hj (steps s f.high)
  rw [h.equal,name,name,steps,h.right.last] at miss
  exact Ne.symm miss

theorem Meet.only (h : Meet s x y f) (a : Recorded s x p e (i+1))
    (b : Recorded s y q e (i+1)) (bound : i ≤ Meet.time s f)
    (v : ℕ) (left : (p.mark v).1 = e) (right : (q.mark v).1 = e) :
    i = Meet.time s f ∧ v = common s f := by
  obtain ⟨u,hu,eu⟩ := a.seen v left
  obtain ⟨w,hw,ew⟩ := b.seen v right
  obtain ⟨lu,lw⟩ := h.first (Names.injective (eu.trans ew.symm))
  unfold Meet.time at *
  refine ⟨by omega,?_⟩
  rcases le_total (steps s f.high) (steps s f.low) with le|le
  · rw [← ew,show w = steps s f.low by omega,h.right_name]
  rw [← eu,show u = steps s f.high by omega,h.left_name]

theorem Track.Recorded.latest (h : Recorded s x p e i) :
    ((nextTrack s x p e i).mark (nextTrack s x p e i).last).1 = e := by
  rw [h.join]
  simp only [nextTrack,put_last,ite_true,Recorded.stamp_epoch]

theorem Meet.test (h : Meet s x y f) (a : Recorded s x p e i) (b : Recorded s y q e i)
    (hi : i ≤ Meet.time s f) :
    (locate (e,nextTrack s x p e i,nextTrack s y q e i)).1 =
      if i = Meet.time s f then common s f else 0 := by
  have size : i < Tree.capacity n m := hi.trans_lt (by
    have lt := h.time_lt
    rwa [width,Nat.add_assoc,show 2+1 = 3 by rfl] at lt)
  have left := a.step size
  have right := b.step size
  rw [(locate_spec ..).1]
  split
  · next hl =>
    obtain ⟨eq,found⟩ := h.only left right hi _ hl b.latest
    rw [ite_eq_left eq,found]
  · next hl =>
    split
    · next hr =>
      obtain ⟨eq,found⟩ := h.only left right hi _ a.latest hr
      rw [ite_eq_left eq,found]
    · next hr =>
      symm
      apply ite_eq_right
      intro eq
      have ll : steps s f.high < i+1 := by unfold Meet.time at eq; omega
      have rr : steps s f.low < i+1 := by unfold Meet.time at eq; omega
      rcases max_choice (steps s f.high) (steps s f.low) with le|le
      · have final : i = steps s f.high := eq.trans le
        apply hr
        rw [show (nextTrack s x p e i).last = num (name s x i) by rfl,final,h.left_name]
        rw [← final]
        exact congrArg Prod.fst (h.right_stamp right rr)
      · have final : i = steps s f.low := eq.trans le
        apply hl
        rw [show (nextTrack s y q e i).last = num (name s y i) by rfl,final,h.right_name]
        rw [← final]
        exact congrArg Prod.fst (h.left_stamp left ll)

end GMP.Search.Climb

