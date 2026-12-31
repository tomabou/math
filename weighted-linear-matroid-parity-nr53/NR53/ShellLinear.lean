import NR53.ShellAll
import NR53.ShellRaysTotal

/-! Concatenating an upper prefix is charged once per returned probe. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Shell
open Reel NR53.Topology UMP.Shell UMP.Shell.Chain UMP.Shell.Chain.Probe
open UMP.Shell.Chain.Probe.Sweep UMP.Shell.TreeTransfer
variable {F X : Type} [Field F] [DecidableEq F] {m p k n h f : ℕ}
open NR53.Transfer

section
open NR53.Shell.Scene
namespace Right
variable (i : Right F)

def recordPrice : ℝ := (i.s.size:ℝ) + i.probes.length * (i.s.span:ℝ)
def actual : ℝ := i.gate.cost + i.recordPrice

theorem enough_real : Budget (recordPrice (F := F)) :=
  fun i => (bare_min i.s).trans (le_add_of_nonneg_right (by positivity))

theorem actual_min : Budget (actual (F := F)) :=
  fun i => (Gate.low i.gate).trans (le_add_of_nonneg_right (zero_le_one.trans (enough_real i)))

theorem emit_actual : Paid F raw final (recordPrice (F := F)) := by
  refine Reel.mapOn (I := Right F) (a := raw) (D := fun j => Gate.Pick j.s.m) (C := fun j => Ray F j.s.m)
    (l := probes) (d := fun _ => Gate.emptyPick) (f := fun _ => Gate.encode)
    (e' := fun _ => tokenOf) (m := fun j => j.s.highRay j.f)
    enough_real low 1 ?_ Paid.input.snd fixed_emptyToken paid_one
  intro j
  simp only [Nat.cast_one,one_mul,recordPrice,cost]
  linarith [Nat.cast_nonneg (α:=ℝ) j.s.size]

theorem paid_actual : Paid F initial final (actual (F := F)) := by
  have d : Paid F initial (fun i : Right F => (i.raw.1,i.gate.raw)) actual :=
    (fixed_end.paid initial actual_min).congr available
  have r : Paid F initial raw (actual (F := F)) :=
    d.fst.pair (d.snd.seq ((Gate.paid_emit.pull gate).mono fun i =>
      le_add_of_nonneg_right (zero_le_one.trans (enough_real i))))
  exact r.seq (emit_actual.mono fun i => le_add_of_nonneg_left
    (zero_le_one.trans (Gate.low i.gate)))

end Right
end

/-! One question at the output-dependent cost, including the gate and all prefix copies. -/
namespace Scene.Question
variable (i : Question F)

def localCost : ℝ := ((i.s.size:ℝ) + (i.s.rays i.k).length * (i.s.span:ℝ)) + i.s.extra i.k

theorem size_local : (i.s.size:ℝ) ≤ i.localCost := by
  refine (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ (i.s.rays i.k).length * (i.s.span:ℝ))).trans ?_
  apply le_add_of_nonneg_right
  unfold extra
  split
  · exact le_rfl
  exact zero_le_one.trans (step_min (i.s,_))

theorem min_local : Budget (localCost (F := F)) :=
  fun i => (bare_min i.s).trans i.size_local

theorem cheap_left : Paid F (fun i : L F => i.val.input) (fun i => i.val.answer)
    (fun i => i.val.localCost) := by
  let z := Fixed.var (F := F) (X := Right.In F)
  have p : Paid F (fun i : L F => i.val.input) (fun i => left (leftId i))
      (fun i => i.val.localCost) := by
    apply ((z.fst.fst.fst.fst.snd.pair (z.fst.fst.snd.get z.snd).fst).paid _
      (fun _ => min_local _)).congr
    intro i
    have h := i.property
    unfold Question.low at h
    change (_, (i.val.s.tape i.val.k).1) = _
    rw [i.val.s.read_tape (by omega)]
    rfl
  apply (p.seq ((left_paid.pull leftId).mono (fun i =>
    size_local i.val))).congr
  intro i
  rw [answer,rays,ite_eq_left (show i.val.s.p+i.val.k ≤ i.val.s.h from i.property)]
  rfl

theorem cheap_right : Paid F (fun i : R F => i.val.input) (fun i => i.val.answer)
    (fun i => i.val.localCost) := by
  let z := Fixed.var (F := F) (X := Right.In F)
  let p := z.fst.fst.fst.fst.fst.fst.snd.snd
  have a : Paid F (fun i : R F => i.val.input) (fun i => (rightId i).initial)
      (fun i => i.val.localCost) :=
    (z.fst.pair (p.inc z.snd)).paid _ (fun i => min_local i.val)
  have b (i : R F) : (rightId i).actual ≤ i.val.localCost := by
    rw [Right.actual,Right.recordPrice,localCost,rays,ite_eq_right (show ¬i.val.s.p+i.val.k ≤ i.val.s.h from i.property),fromHigh,List.length_map,extra,ite_eq_right (show ¬i.val.s.p+i.val.k ≤ i.val.s.h from i.property),add_comm]
    exact add_le_add le_rfl (rightId i).ok.weight
  apply (a.seq ((Right.paid_actual.pull rightId).mono b)).congr
  intro i
  rw [answer,rays,ite_eq_right (show ¬i.val.s.p+i.val.k ≤ i.val.s.h from i.property)]
  rfl

theorem paid_local : Paid F input answer (localCost (F := F)) := by
  let z := Fixed.var (F := F) (X := Right.In F)
  let y := z.fst.fst.fst.fst.fst.fst.snd
  exact Paid.test (p := low) min_local (((y.snd.inc z.snd).atMost y.fst).paid input min_local)
    cheap_left cheap_right

end Scene.Question

/-! Summing the cost of all stages, including all witness lists and the preparation of the static graph. -/
section
open NR53.Shell.Scene Finset
namespace Request
variable (r : Request F)

def windowTime := r.s.time
def columnTime (i : ℕ) :=
  (r.s.size:ℝ) + (r.s.rays (i+1)).length * (r.s.span:ℝ) + r.s.extra (i+1)

omit [DecidableEq F] in
theorem own_min : Budget (windowTime (F:=F)) := fun i => minimum i.s

theorem column_min (i : ℕ) (u : i < r.limit) : 1 ≤ r.columnTime i :=
  Question.min_local (ask ⟨r,i,u⟩)

theorem column_sum :
    ∑ i ∈ Finset.range r.limit, r.columnTime i ≤ (12:ℕ)*r.windowTime := by
  have a := r.s.sum_extra r.bound
  have q : r.limit*r.s.size +
      (∑ i ∈ Finset.range r.limit, (r.s.rays (i+1)).length)*r.s.span ≤ 4*r.s.units := by
    have b : r.limit ≤ 2*r.s.span := by have := r.bound;unfold span;omega
    refine (Nat.add_le_add (Nat.mul_le_mul_right _ b)
      (Nat.mul_le_mul_right _ r.count_rays)).trans ?_
    unfold units
    nlinarith
  have t : (r.limit:ℝ)*r.s.size +
      (∑ i ∈ Finset.range r.limit, ((r.s.rays (i+1)).length:ℝ))*r.s.span ≤ 4*r.s.time :=
    by unfold Scene.time; exact_mod_cast q
  simp only [columnTime,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul]
  unfold windowTime
  push_cast at a ⊢
  linarith

theorem paid_linear : Paid F input out (windowTime (F := F)) := by
  have d : Paid F input loaded (windowTime (F := F)) :=
    (Paid.input.fst.seq (paid_whole.pull s)).pair Paid.input.snd
  apply d.seq
  refine Paid.sumTab (n := limit) (U := columnTime) (f := items) own_min
    column_min 12 column_sum
    Paid.input.snd ((fixed_nil fixed_emptyToken).paid _ own_min) ?_
  let z := Fixed.var (F := F) (X := (Whole F × ℕ) × ℕ)
  have p : Paid F (fun j : Moment F => (j.1.loaded,j.2.val))
      (fun j => (ask j).input) (fun j => j.1.columnTime j.2.val) :=
    (z.fst.fst.pair (z.snd.inc (.num 1))).paid _ (fun j => Question.min_local (ask j))
  exact p.seq (Question.paid_local.pull ask)

end Request
end

end NR53.Shell
