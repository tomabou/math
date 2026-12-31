import Rank2.Forest.Leaf

/-! The simultaneous bottom step. The balanced merge for many assigned
links uses the same strips as the descent. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Secant
open Internal Circuit Duo Component Micro Code Job
open scoped Classical

variable {m n h d s : ℕ} {I J T K : Type} [Fintype I] [Online.Address I] [Field K] {g : Gauge K}
    {P Q : Palette m J T K} {c : J} {N : Node m I}
    {x y : Fin m → K} {L : Capacity} {j : Fin m} {f : I → Face m}
    {A : Wire} {a : A K} {Z : Code A (Point d)} {z : Fin d → K}
    {E : Engine d m J} {q : Desk A m J T (count N.area)} {hd : 15 ≤ d} {X : Code A (Point m)}

def item (hd : 15 ≤ d) (Z : Code A (Point d)) (X : Code A (Point m))
    (c : J) (T : Type) (u : Face m) : Job A m J T :=
  (Face.request c c u).job hd Z X

@[noinline,nospecialize] def batch (hd : 15 ≤ d) (Z : Code A (Point d)) (X : Code A (Point m))
    (c : J) (T : Type) (f : I → Face m) :=
  (Online.ordered Finset.univ).map fun i => item hd Z X c T (f i)

theorem item_rules (u : Face m) :
    (item hd Z X c T u).rules = [Signal.rule c (signal u)] := by
  simp [item,Face.request,witness,Request.job,signal,Signal.rule]

theorem batch_rules :
    tests (batch hd Z X c T f) = ruleList c (signal ∘ f) := by
  simp [batch,Job.tests,List.flatMap_map,item_rules,ruleList]

theorem batch_length : (batch hd Z X c T f).length = Fintype.card I := by simp [batch]

theorem batch_small (u : Face m) : 1+count (item hd Z X c T u).sites+
    weight (item hd Z X c T u).rules ≤ 656 :=
  Request.volume (u := Face.request c c u) (outward_weight _)

theorem batch_volume : volume (batch hd Z X c T f) ≤ 656*Fintype.card I := by
  rw [←batch_length (hd := hd) (Z := Z) (X := X) (c := c) (T := T) (f := f)]
  unfold batch
  generalize (Online.ordered (Finset.univ : Finset I)) = l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.length_cons,volume_cons,Nat.mul_succ,add_comm _ 656]
    exact Nat.add_le_add (batch_small _) ih

theorem batch_scope (hf : ∀ i, win N j hd z c P i (f i)) :
    Inside (footprint (batch hd Z X c T f)) N.area := by
  intro p hp
  obtain ⟨u,hu,he⟩ := areas_iff.mp hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  exact N.inc i _ ((trial_info (hf i).1).2.2 _ he)

omit [Fintype I] [Online.Address I] in
theorem batch_valid (hf : ∀ i, win N j hd z c P i (f i)) (hj : Only N.axes j) :
    ∀ i, Signal.valid N i (signal (f i)) := by
  intro i
  obtain ⟨hi,hj',_⟩ := trial_info (hf i).1
  exact ⟨hi,by rw [signal,hj']; exact hj.1⟩

abbrev Reply (A : Wire) (m : ℕ) (I : Type) := Flow A (fun _ : I → Signal m => Point m)

variable [Fintype J]

def leaf (E : Engine d m J) (Z : Code A (Point d)) (N : Node m I)
    (c : J) (q : Desk A m J T (count N.area)) (j : Fin m) (hd : 15 ≤ d) (s : ℕ) :
    Reply A m I :=
  (Flow.assured (solvers (N := N) hd Z c q j)).bind fun f =>
    let l := batch hd Z q.center c T f
    if he : Inside (footprint l) N.area then
      Flow.send (signal ∘ f) (pile E Z s l (q.narrow he))
    else Flow.fail

variable [DecidableEq K]

theorem batch_good (hE : Rated E L) (hL : Limits L h)
    (hq : Loaded g L n q a P x (points N.area)) (hz : Alphabet g L Z a z)
    (hx : Stage.Bounded g h x) (hf : ∀ i, win N j hd z c P i (f i)) :
    ∀ u ∈ batch hd Z q.center c T f, Good g L a P x u := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  exact Request.job_ok hd (hf i).2 hq hE hz hx hL.room

def leafW (L : Capacity) (s r : ℕ) := r*L.rate + work L s (656*r)

theorem leaf_ok (hd : 15 ≤ d) (hE : Rated E L) (hL : Limits L h)
    (hq : Loaded g L (n+1) q a P x (points N.area)) (hz : Alphabet g L Z a z)
    (hx : Stage.Bounded g h x) (h : Diff N c P x Q y) (hj : Only N.axes j)
    (hs : count N.area ≤ L.size) (hu : 656*Fintype.card I ≤ L.length)
    (hn : Fintype.card I ≤ 2^s) :
    Arrives g (leaf E Z N c q j hd s) a (Answer N g L c P x)
      (leafW L s (Fintype.card I)) L.peak := by
  unfold leaf
  have ha := winners hd hE hL hq hz h hj
  refine (Arrives.bind (v := work L s (656*Fintype.card I)) (b := L.peak) ha ?_).weaken
    le_rfl (max_le le_rfl le_rfl)
  rintro f b ⟨hf,hb⟩
  subst b
  have hi := batch_scope (Z := Z) (X := q.center) hf
  dsimp only
  rw [dite_eq_left hi]
  have hh := batch_volume (hd := hd) (Z := Z) (X := q.center) (c := c) (T := T) (f := f)
  have he := pile_ok (hq.narrow hi) hE hz (hi.count_le.trans hs) (hh.trans hu)
    (batch_length.le.trans hn) (batch_good hE hL hq hz hx hf)
  obtain ⟨t,ht,ho⟩ := he
  rw [batch_rules] at ho
  exact Arrives.send (ht.weaken (by unfold work; gcongr) le_rfl)
    ⟨batch_valid hf hj,ho.mono hi⟩

end Rank2.Forest.Secant
