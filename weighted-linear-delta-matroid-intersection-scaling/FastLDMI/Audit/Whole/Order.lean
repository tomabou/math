import FastLDMI.Audit.Whole.Record
import FastLDMI.Audit.DigitSteps.Optimizer

/-! # Projection of the joint journal to the actual calls and divisions -/

open LDMI
namespace FastLDMI.Whole
open Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [DecidableEq K] {n x y W : ℕ}


open Scaling.DigitSteps

variable {A B C D E U V S : Type} {o : LDMI.Ops U V} {m : ℕ}
  {M : Type} {R : Scaling.Routines M S m}

def pick : Event R → Option Scaling.DigitSteps.Event
  | .reduction _ => none
  | .scaling b => event b

/-- A proof-only projection onto the scaling calls and exact halvings. -/
def highlights (l : Tape R) := l.filterMap pick

theorem highlight_shell (R : Scaling.Routines M S m) (l : List LDMI.Event) :
    highlights (shell R l) = [] := by
  induction l with
  | nil => rfl
  | cons _ _ h => exact h

theorem highlight_inner (l : Log R) :
    highlights (inner l) = events l := by
  simp [highlights,inner,events,List.filterMap_map,Function.comp_def,pick]

theorem highlight_append (l s : Tape R) :
    highlights (l ++ s) = highlights l ++ highlights s := List.filterMap_append

theorem highlight_join (a : List LDMI.Event) (l : Tape R) (b : List LDMI.Event) :
    highlights (join a l b) = highlights l := by
  simp only [join,highlight_append,highlight_shell,List.nil_append,List.append_nil]

theorem splice_core {f : A → E × B} {g : E × C → D}
    {p : LDMI.Code o f} {q : LDMI.Code o g} {r : Route R B C}
    {u : A} {w : D} {l : Tape R} (h : splice p q r u w l) :
    ∃ a z i, p.Exec u a ∧ r a.value.2 z i ∧ highlights l = highlights i := by
  obtain ⟨a,z,i,_,t,e,_,_,rfl⟩ := h
  exact ⟨a,z,i,t,e,highlight_join _ _ _⟩

theorem one_core {r : Route R (ℚ × A) B} {u : A} {v : B} {l : Tape R}
    (h : withOne r u v l) : ∃ i, r (1,u) v i ∧ highlights l = highlights i := by
  obtain ⟨i,e,rfl⟩ := h
  have z : ((eval (Signed.one A) u).value.1 : ℚ) = 1 := by
    rw [(eval_spec _ _).1]
    exact Int.cast_one
  rw [z] at e
  refine ⟨i,e,?_⟩
  rw [highlight_append,highlight_inner,events_append,events_embed,free_eval _ rfl]
  rfl

omit [DecidableEq K] in
theorem order_reserved (v : Backend n x y K) (pos : 0 < v.multiplier)
    {A : X n x y K} {c : Costs n x y}
    (hc : ∀ i, (c i).natAbs ≤ Scaling.sourceBound (dim n x y) W)
    {b : Bits n x y} {l : Tape (calls v)}
    (h : script (reservedScript v) (A,dim n x y,c) b l) :
    ∃ k ≤ Scaling.horizon (v.multiplier * dim n x y) W, highlights l = .first :: rounds k := by
  obtain ⟨j,r,rfl⟩ := h
  unfold reservedScript at r
  obtain ⟨a,i,t,e,g,q⟩ := seq_events r
  rw [highlight_inner,q,local_events e,free_eval _ rfl,List.nil_append]
  rw [execute] at e
  have eq : a = (A,((v.multiplier * dim n x y : ℕ) : ℤ),c) := by
    rw [e.1,(eval_spec _ _).1,Nat.cast_mul]
  rw [eq] at g
  have fit (i : I n x y) : (c i).natAbs ≤ Scaling.sourceBound (v.multiplier * dim n x y) W :=
    (hc i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ pos)) _)
  exact (optimizer_observed (Nat.mul_pos pos (dim_pos n x y)) fit g).order

theorem order_pass (v : Backend n x y K) (pos : 0 < v.multiplier)
    {p : Parity n x y K} (hp : Valid p W)
    {b : Selection n x y} {l : Tape (calls v)} (r : pass v p b l) :
    ∃ k ≤ Scaling.horizon (v.multiplier * dim n x y) W, highlights l = .first :: rounds k := by
  unfold pass at r
  obtain ⟨_,s,u⟩ := one_core r
  obtain ⟨a,_,_,e,g,z⟩ := splice_core s
  obtain ⟨_,_,d,valid⟩ := prep_slots hp e
  rw [u,z]
  unfold feed at g
  have eq : payload a.value.2 =
      ((payload a.value.2).1,(dim n x y : ℤ),(payload a.value.2).2.2) :=
    Prod.ext rfl (Prod.ext d rfl)
  rw [eq] at g
  exact order_reserved v pos (W:=W) valid.bounded g

theorem order_outer (v : Backend n x y K) (pos : 0 < v.multiplier)
    {J : IntegerInput n x y K} (h : IsSkew J)
    {s : LDMI.Result n x y} {l : Tape (calls v)} (r : outer v J s l) :
    ∃ k ≤ Scaling.horizon (v.multiplier * dim n x y) (maxWeight J),
      highlights l = .first :: rounds k := by
  unfold outer at r
  obtain ⟨a,_,_,e,g,z⟩ := splice_core r
  rw [(LDMI.Code.limits e).1] at g
  rw [z]
  exact order_pass v pos (valid h) g

end
end FastLDMI.Whole
