import Rank2.Forest.Responses
import Rank2.Forest.Serial

/-! Packing the short requests as simultaneous jobs. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Ballot
open Internal Circuit Duo Micro Code Run
open scoped Classical

variable {m p k d t b h : ℕ} {K : Type} [Field K] {A : Wire}
    {Y : Memory m p} {o : Ballot Y} {r : Answers o}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {P : Board m p K} {g : Gauge K} {x : A K} {y : Fin m → K}
    {Z : Code A (Point d)} {z : Fin d → K} {hd : 15 ≤ d} {X : Code A (Point m)}

abbrev Index (o : Ballot Y) := ↥o.starts ⊕ ↥o.outside

def order (o : Ballot Y) : o.Index → ℕ :=
  Sum.elim (fun i => i.val.val) (fun i => m+(Y.forest.tree i.val).root.val)

namespace Answers

def entry (r : Answers o) : o.Index → Request m (Channel p) Unit
  | .inl i => o.opener i (r.start i)
  | .inr i => o.flanker i (r.face i)

def jobs (r : Answers o) (hd : 15 ≤ d) (Z : Code A (Point d)) (X : Code A (Point m)) :=
  (serial o.order).map fun i => (r.entry i).job hd Z X

theorem length :
    (r.jobs hd Z X).length = o.starts.card + o.outside.card := by simp [jobs,Index]

theorem weight (r : Answers o) (i : o.Index) : (r.entry i).rule.weight ≤ 648 := by
  cases i
  · exact (show 3 ≤ 648 by decide)
  · exact outward_weight _

theorem volume :
    Job.volume (r.jobs hd Z X) ≤ 656*(o.starts.card + o.outside.card) := by
  rw [jobs,Job.volume,List.map_map,sum_serial]
  refine (Finset.sum_le_sum (g := fun _ : o.Index => 656) fun i _ =>
    Request.volume (hd := hd) (Z := Z) (X := X) (r.weight i)).trans ?_
  simp [Index,Nat.mul_comm]

theorem requests (he : Clear P.read (Job.tests (r.jobs hd Z X))) (i : o.Index) :
    (r.entry i).rule.value P.read ≠ 0 := by
  rw [Job.tests,jobs,List.flatMap_map] at he
  simpa only [Function.comp_apply,Request.job,clear_cons,Test.value_single,Circuit.clear_nil,and_true] using
    (clear_bind.mp he i (by simp))

end Answers

theorem ready.inside (ho : o.Valid k C R v u)
    (hr : o.ready hd z (Board.place C R v u) r) (i : o.Index) :
    Y.forest.active (r.entry i).i = true ∧ Y.forest.active (r.entry i).j = true := by
  cases i with
  | inl i => exact ⟨(ho.second i).2.1,(ho.second i).2.2.1⟩
  | inr i => exact ⟨(hr.2 i).active,Y.cover.inside i.val _ (hr.2 i).onTree.near⟩

theorem ready.scope (ho : o.Valid k C R v u) (hr : o.ready hd z (Board.place C R v u) r) :
    Inside (Job.footprint (r.jobs hd Z X)) Y.forest.active := by
  intro j hj
  obtain ⟨l,hl,he⟩ := areas_iff.mp hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  have hi := hr.inside ho i
  rcases pair_cases (show pairMask (r.entry i).i (r.entry i).j j = true from he) with rfl|rfl
  · exact hi.1
  · exact hi.2

theorem ready.success (hr : o.ready hd z P r) (i : o.Index) :
    (r.entry i).Success hd z P := by
  cases i with
  | inl i => exact hr.1 i
  | inr i => exact (hr.2 i).success

theorem ready.proposals [DecidableEq K] (hr : o.ready hd z P r)
    (hz : Cost g Z x z 0 b) (hx : Cost g X x y 0 t) (hh : t+b+3 ≤ h) :
    ∀ l ∈ r.jobs hd Z X, Job.Proposal g h x P y l := by
  intro l hl
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  exact Job.micro hd (hr.success i) hz hx hh

end Rank2.Forest.Ballot
