import Rank2.Forest.QueueOrder
import Rank2.Forest.Ballot

/-! Screening eligibility. A positive earlier report can suspend the
whole internal scan in a single-request pass. The absence tests below
read the flags that define the first two answer supports. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace QueueOrder

variable {A : Wire} {I K : Type} [Field K] [DecidableEq K]
    {x : A K} {g : Gauge K} {w : ℕ}

def filter (q : I → Code A Flag) : List I → Select A (List I)
  | [] => .label []
  | i::l =>
    .branch (q i)
      ((filter q l).bind fun y => .label (i::y))
      (filter q l)

theorem filtered {q : I → Code A Flag} {e : I → Bool}
    (hq : ∀ i, Meets ((q i).run (height g) x) (e i) w 0) (l : List I) :
    Selects g (filter q l) x (fun y => y = l.filter e) (l.length*(w+1)) 0 := by
  induction l with
  | nil => exact Selects.label rfl
  | cons i l ih =>
    rw [filter,List.filter_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine Selects.branch (b:=0) (hq i) ?_
    by_cases h : e i = true
    · rw [ite_eq_left h,ite_eq_left h]
      exact ih.map (fun _ he => congrArg _ he)
    rw [ite_eq_right h,ite_eq_right h]
    exact ih

variable [Fintype I]

def present (s : Finset I) : Select A Bool :=
  (Flow.first (fun i => .flag (decide (i ∈ s))) Finset.univ.toList).bind fun i =>
    .label i.isSome

theorem present_ok (g : Gauge K) (x : A K) (s : Finset I) :
    Selects g (present s) x (fun t => t = true ↔ s.Nonempty) (Fintype.card I*2) 0 := by
  have h := Selects.first (g:=g) (a:=x) (w:=1) (h:=0)
    (l:=Finset.univ.toList) (F:=fun i => decide (i ∈ s))
    (q:=fun i => .flag (decide (i ∈ s))) (fun _ _ => ⟨rfl,le_rfl,le_rfl⟩)
  rw [Finset.length_toList,Finset.card_univ] at h
  refine h.map ?_
  rintro (_|i) ht
  · have hn : ¬s.Nonempty := by
      rintro ⟨i,hi⟩
      have := ht i (by simp)
      simp [hi] at this
    simp [hn]
  exact ⟨fun _ => ⟨i,of_decide_eq_true ht.2⟩,fun _ => rfl⟩

variable {m p : ℕ} {Y : Memory m p}

def bypass (o : Ballot Y) (single : Bool) : Select A Bool :=
  if single then
    (present o.starts).bind fun b =>
    (present o.outside).bind fun c => .label (b || c)
  else .label false

theorem bypass_ok (g : Gauge K) (x : A K) (o : Ballot Y) (single : Bool) :
    Selects g (bypass o single) x
      (fun b => b = true ↔ single = true ∧ (o.starts.Nonempty ∨ o.outside.Nonempty)) (4*m) 0 := by
  unfold bypass
  cases single
  · exact Selects.label (by simp)
  have hh : Fintype.card Y.nodes ≤ m := Y.cover.bound.trans (Charge.count_le _)
  refine ((present_ok g x o.starts).bind (v:=Fintype.card Y.nodes*2) (b:=0)
    ?_).weaken (by rw [Fintype.card_fin]; omega) le_rfl
  intro b hb
  refine (present_ok g x o.outside).map ?_
  intro c hc
  simp [hb,hc]

end QueueOrder
end Rank2.Forest
