import NR53.StackRunCell
import NR53.StackRunSamples

/-! A written stack entry persists forever during refilling. All entries above the last push retain the default frame. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill.Fast
open Finset Front Phys Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r : ℕ}
  {x : File F} {d : Table} {ι : Type*} {T : ι → ℝ}

def depth (x : File F) (i o : ℕ) := (state x i o).2.1.1
def read (x : File F) (i o : ℕ) := (x.cell i o).2.2.2.2
def missing (F : Type) [Field F] := (blankPile F).2.2 0

theorem depth_add (y : (x.flags o).2.2.2.2 i = true) :
    depth x i (o+1) = depth x i o+1 := by
  rw [depth,state_add y];rfl

theorem depth_skip (y : (x.flags o).2.2.2.2 i ≠ true) :
    depth x i (o+1) = depth x i o := congrArg (fun q : Info F => q.2.1.1) (state_skip y)

theorem depth_mono (x : File F) (i : ℕ) (h : a ≤ b) : depth x i a ≤ depth x i b := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b r ih =>
    by_cases y : (x.flags b).2.2.2.2 i = true
    · rw [depth_add y];exact Nat.le_succ_of_le ih
    rw [depth_skip y];exact ih

theorem read_step (h : depth x i o ≠ j) : read x i (o+1) j = read x i o j := by
  change (x.write i o (x.cell i o)).2.2.2.2 j = _
  change (x.cell i o).2.2.2.1 ≠ j at h
  simp only [File.write]
  split
  · simp only [Pile.add,store_other _ _ (Ne.symm h)];rfl
  rfl

theorem read_kept (h : a ≤ b) (l : j < depth x i a) :
    read x i b j = read x i a j := by
  induction b,h using Nat.le_induction with
  | base => rfl
  | succ b r ih =>
    rw [read_step (l.trans_le (depth_mono x i r)).ne',ih]

theorem read_at (h : o < b) (e : (x.flags o).2.2.2.2 i = true) :
    read x i b (depth x i o) = frame x i o (state x i o) := by
  have u : depth x i o < depth x i (o+1) := (depth_add e).symm ▸ Nat.lt_succ_self _
  rw [read_kept h u]
  exact frame_at e (x.cell i o)

theorem read_missing (h : depth x i m ≤ j) : read x i m j = missing F := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have g := ih ((depth_mono _ _ (Nat.le_succ m)).trans h)
    by_cases y : (x.flags m).2.2.2.2 i = true
    · rw [read_step (show depth x i m ≠ j from Nat.ne_of_lt
        (show depth x i m+1 ≤ j from (depth_add y) ▸ h)),g]
    change (x.write i m (x.cell i m)).2.2.2.2 j = _
    rw [File.write,ite_eq_right y]
    exact g

/-! Binary search on sampled heights, including empty intervals and the empty stack. -/
section

def test (g : Index F) (n i j k : ℕ) :=
  if decide (k < n) then decide (j < (g (k+1) i).2.1.1) else true

def locate (g : Index F) (n i j : ℕ) := Bisect.boundary (test g n i j) n

variable {v : Ranges}

theorem located (g : Index F) (n i j : ℕ) :
    let k := locate g n i j
    k ≤ n ∧ (k < n → j < (g (k+1) i).2.1.1) ∧
      (0 < k → (g k i).2.1.1 ≤ j) := by
  let k := locate g n i j
  have c : test g n i j n = true := by simp [test]
  obtain ⟨b,l,r⟩ := Bisect.spec c
  change k ≤ n at b
  change test g n i j k = true at l
  refine ⟨b,?_,?_⟩
  · intro h
    rw [test,ite_eq_left (decide_eq_true h)] at l
    exact of_decide_eq_true l
  intro h
  have t : test g n i j (k-1) = false := r h
  rw [test,ite_eq_left (decide_eq_true (by omega : k-1 < n)),Nat.sub_add_cancel h] at t
  exact Nat.le_of_not_gt (of_decide_eq_false t)

namespace Good
variable (g : Good x v)
include g

theorem height_at (b : k < v.1.1) (l : cut v.1 k ≤ o)
    (u : o ≤ cut v.1 (k+1)) (e : i < x.width) :
    depth x i o = depth x i (cut v.1 k) + (o - v.2.1 k i) := by
  unfold depth
  rw [g.state_at b l u e]
  simp only [block,jump]
  split
  · rfl
  next h => rw [Nat.sub_eq_zero_of_le (le_of_not_gt h),Nat.add_zero]

theorem owner (e : i < x.width) (z : j < depth x i x.count) :
    let k := locate (sample x v) v.1.1 i j
    k < v.1.1 ∧ depth x i (cut v.1 k) ≤ j ∧ j < depth x i (cut v.1 (k+1)) := by
  intro k
  obtain ⟨b,l,r⟩ := located (sample x v) v.1.1 i j
  change k ≤ v.1.1 at b
  have a : depth x i (cut v.1 k) ≤ j := by
    rcases k.eq_zero_or_pos with h|h
    · rw [h,g.partition.zero];exact Nat.zero_le _
    have t : (sample x v k i).2.1.1 ≤ j := r h
    rwa [g.sample_at e b] at t
  have u : k < v.1.1 := b.lt_of_ne (by
    intro h
    rw [h,g.partition.last] at a
    exact z.not_ge a)
  have t : j < (sample x v (k+1) i).2.1.1 := l u
  rw [g.sample_at e u] at t
  exact ⟨u,a,t⟩

theorem locate_end (e : i < x.width) (z : depth x i x.count ≤ j) :
    locate (sample x v) v.1.1 i j = v.1.1 := by
  obtain ⟨b,l,_⟩ := located (sample x v) v.1.1 i j
  refine b.eq_or_lt.resolve_right ?_
  intro h
  have t := l h
  rw [g.sample_at e h] at t
  exact t.not_ge ((depth_mono x i (g.partition.upper h)).trans z)

end Good

end

/-! Recover an arbitrary saved frame from the sampled boundaries and a single search, including the previous pin, length and table. -/
section

abbrev Cache (F : Type) := Panel F × Index F

def cache (x : File F) (v : Ranges) : Cache F :=
  (((x,v),totals x),sample x v)

def atIndex (q : Cache F) (i j k : ℕ) :=
  let x := q.1.1.1
  let v := q.1.1.2
  let y := q.2 k i
  let o := v.2.1 k i + (j-y.2.1.1)
  if k < v.1.1 then
    frame x i o (block x v q.1.2 k i o y)
  else missing F

def query (q : Cache F) (i j : ℕ) :=
  atIndex q i j (locate q.2 q.1.1.2.1.1 i j)

def cell (q : Cache F) (i : ℕ) : Cell F :=
  let v := q.2 q.1.1.2.1.1 i
  (v.1.1,v.1.2,v.2.1.2,v.2.1.1,query q i)

variable {v : Ranges}
namespace Good
variable (g : Good x v)
include g

theorem index_value (e : i < x.width) (b : k < v.1.1)
    (l : depth x i (cut v.1 k) ≤ j) (u : j < depth x i (cut v.1 (k+1))) :
    atIndex (cache x v) i j k = read x i x.count j := by
  let o := v.2.1 k i + (j-depth x i (cut v.1 k))
  rw [g.height_at b (g.partition.step _ b).le le_rfl e] at u
  have r : v.2.1 k i ≤ o := Nat.le_add_right _ _
  have h : cut v.1 k ≤ o := (g.inside k b i e).1.trans r
  have p : o < cut v.1 (k+1) := by unfold o;omega
  have a : depth x i o = j := by
    rw [g.height_at b h p.le e];unfold o;omega
  have m := read_at (p.trans_le (g.partition.upper b)) ((g.live k b o h p i e).2 r)
  rw [a] at m
  simp only [atIndex,cache,ite_eq_left b,g.sample_at e b.le]
  rw [m,g.state_at b h p.le e]
  rfl

theorem query_value (e : i < x.width) (j) :
    query (cache x v) i j = read x i x.count j := by
  rcases lt_or_ge j (depth x i x.count) with h|h
  · obtain ⟨b,l,u⟩ := g.owner e h
    exact g.index_value e b l u
  simp only [query,cache,g.locate_end e h,atIndex,ite_eq_right (lt_irrefl _),read_missing h]

theorem cell_value (e : i < x.width) :
    cell (cache x v) i = x.cell i x.count := by
  have h : query (cache x v) i = read x i x.count := funext (g.query_value e)
  change ((sample x v v.1.1 i).1.1,(sample x v v.1.1 i).1.2,(sample x v v.1.1 i).2.1.2,
      (sample x v v.1.1 i).2.1.1,query (cache x v) i) = _
  rw [h,g.final_state e]
  rfl

end Good

end

end NR53.Branched.Refill.Fast
