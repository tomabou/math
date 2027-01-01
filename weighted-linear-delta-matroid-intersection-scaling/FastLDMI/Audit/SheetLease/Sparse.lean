import FastLDMI.Audit.SheetLease.Replace

/-! # Right-to-left visits to each sparse destination -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.SheetLease
open Arbor Unroll Shear Mutation Steps
noncomputable section

set_option maxHeartbeats 46000
variable {V W K : Type} [DecidableEq V] [Field K]

variable [DecidableEq K]

/-- No continuation of a recursive call reads the earlier directory.
It uses the returned directory and the previously captured row handle. -/
def folded (w : Axis W) (g : W → K) (f : V → K) :
    List V → Matrix V W K → Update V W K
  | [],A => ⟨A,[.load,.tag,.branch],[]⟩
  | j::l,A =>
    let t := folded w g f l A
    let q := hit w g f j t.value
    ⟨q.value,[.tag,.branch,.load,.load,.load,.jump] ++ t.events ++ [.jump] ++ q.events,
      t.writes ++ q.writes⟩

theorem folded_correct (w : Axis W) (g : W → K) (f : V → K)
    (l : List V) (A : Matrix V W K) :
    (folded w g f l A).Correct A (Pulse.roll l Pulse.ref A (Shear.hit w g f)) := by
  induction l with
  | nil => exact ⟨rfl,rfl,fun _ h => h⟩
  | cons j l ih =>
    obtain ⟨e,t,s⟩ := ih
    obtain ⟨r,u,b⟩ := hits w g f j (folded w g f l A).value
    simp only [folded,Update.Correct,Pulse.roll,Pulse.ref_time,Pulse.ref_val,
      List.length_append,List.length_cons,List.length_nil]
    rw [← e]
    refine ⟨r,?_,?_⟩
    · omega
    · intro H h
      rw [History.follow_append]
      exact b _ (s H h)

def sparse (w : Axis W) (l : List V) (h : V) (f : V → K) (A : Matrix V W K) :=
  let r := A h
  let s := folded w r f l A
  ({ s with events := [.load,.load,.fetch,.jump] ++ s.events } : Update V W K)

theorem sparse_correct (w : Axis W) (l : List V) (h : V)
    (f : V → K) (A : Matrix V W K) :
    (sparse w l h f A).Correct A (Shear.sparse w l h f A) := by
  obtain ⟨e,t,s⟩ := folded_correct w (A h) f l A
  refine ⟨e,?_,s⟩
  simp only [sparse,List.length_append,t]
  rfl

/-- The handle remains valid at all intervening cell writes, including
when the current sparse index is the source index itself. -/
theorem pinned (w : Axis W) (l : List V) (h : V) (f : V → K)
    {A : Matrix V W K} {H : History V (W → K)} (shown : H.Shows A) :
    let u := sparse w l h f A
    (H.follow u.writes).Shows u.value ∧
      ∀ l r, u.writes = l ++ r →
        (H.follow l).row (H.head h) = some (A h) ∧
        (H.follow u.writes).next = (H.follow l).next + r.length := by
  refine ⟨(sparse_correct w l h f A).2.2 H shown,?_⟩
  intro L R e
  exact ⟨H.captured shown h L,by rw [e,History.follow_append,History.count]⟩

open Scan.Machine.Code (visits)

omit [DecidableEq V] [Field K] [DecidableEq K] in
private theorem constant {cost : V → ℕ} {t : ℕ} (h : ∀ i, cost i = t) (l : List V) :
    visits cost l = l.length*(t+4) := by
  induction l with
  | nil => simp [visits]
  | cons i l ih => rw [visits,h,ih,List.length_cons,Nat.succ_mul,add_comm]

theorem hit_time (w : Axis W) (g : W → K) (f : V → K) (j : V) (A : Matrix V W K) :
    (Shear.hit w g f j A).time = 10 + (14+19*w.len)*(hit w g f j A).writes.length := by
  simp only [Shear.hit,Pulse.bind_time,Pulse.read,Pulse.fzero,Pulse.test_time,
    Pulse.ref_time,Pulse.put,decide_eq_true_eq,hit]
  split
  · rfl
  simp only [addRow,write,List.length_cons,List.length_nil,Pulse.tab]
  erw [constant (t:=15) (fun _ => rfl) w.indices]
  unfold Axis.len
  ring

theorem folded_time (w : Axis W) (g : W → K) (f : V → K) (l : List V)
    (A : Matrix V W K) :
    (folded w g f l A).events.length =
      3 + 17*l.length + (14+19*w.len)*(folded w g f l A).writes.length := by
  induction l with
  | nil => simp [folded]
  | cons j l ih =>
    simp only [folded,List.length_append,List.length_cons,List.length_nil,
      (hits w g f j (folded w g f l A).value).2.1,hit_time,ih,Nat.mul_add]
    ring

theorem sparse_time (w : Axis W) (l : List V) (h : V)
    (f : V → K) (A : Matrix V W K) :
    (Shear.sparse w l h f A).time =
      7 + 17*l.length + (14+19*w.len)*(sparse w l h f A).writes.length := by
  rw [← (sparse_correct w l h f A).2.1]
  simp only [sparse,List.length_append,List.length_cons,List.length_nil,folded_time]
  omega

omit [DecidableEq K] in
theorem replace_time (v : Axis V) (A : Matrix V V K) (h : V) (d : V → K) :
    (Shear.replace v A h d).time = 15 + 15*v.len := by
  simp only [Shear.replace,Pulse.bind_time,Pulse.read,Pulse.tab,Pulse.put,Pulse.ref_time]
  erw [constant (t:=11) (fun _ => rfl) v.indices]
  unfold Axis.len
  ring


end
end FastLDMI.Audit.SheetLease
