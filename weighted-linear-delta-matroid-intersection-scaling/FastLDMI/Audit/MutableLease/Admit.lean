import FastLDMI.Audit.MutableLease.Edit

/-! # Each admission reads just one bit before choosing whether to insert -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Steps Micro
noncomputable section
set_option maxHeartbeats 140000

open Blocking.Route Blocking.Route.Pipe.Memo.Conveyor
open Control
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] (w : Zone I X K)
local notation "Bk" => CacheBook I X K
local notation "Fd" => ForkData I X K
local notation "Si" => Sides I
local notation "Pick" => Bk × Reply I K

omit [Fintype X] in
theorem retarget {A B : Type} {f g : A → B} {n : ℕ}
    (p : Program w n f) (e : ∀ x, f x = g x) (x : A) :
    (p.asFunction e).time x = p.time x := by
  have h := funext e
  subst g
  rfl

theorem admit_time (v : Bk) (a : X) (x : I → K) :
    (addMemo w).time (v,a,x) = 16 + 1 +
      if a ∈ v.1.used then 3 else (newMemo w).time (v,a,x) := by
  unfold addMemo
  rw [retarget]
  change 16 + 1 + (if decide (a ∈ v.1.used) then 3 else (newMemo w).time (v,a,x)) = _
  simp only [decide_eq_true_eq]

def taken (v : Bk) (a : X) (x : I → K) : Evaluation Bool :=
  let q := arg (v,a,x)
  let f := (left (left q)).compose fun m => ⟨m.used,[.load]⟩
  (f.paired (left (right q))).compose
    (runMicro (Micro.Code.atom (K:=K) (.test w.dex)))

omit [Fintype I] [Fintype X] in
theorem taken_exact (v : Bk) (a : X) (x : I → K) :
    (taken w v a x).Emits (decide (a ∈ v.1.used)) 16 :=
  ⟨rfl,rfl⟩

def admission (clear : Finset I) (v : Bk) (a : X) (x : I → K) :=
  (taken w v a x).cond (fun _ => left (arg (v,a,x)))
    (fun _ => writeWith w clear v a x)

theorem admission_exact (v : Bk) (a : X) (x : I → K) :
    Matches (admission w ∅ v a x) ((addMemo w).run (v,a,x)) := by
  have l : (left (arg (v,a,x))).Emits v 3 := ⟨rfl,rfl⟩
  have h := (taken_exact w v a x).cond (q:=fun _ => left (arg (v,a,x)))
    (v:=fun _ => write w v a x) l (write_exact w v a x)
  refine ⟨h.1.trans ?_,h.2.trans ?_⟩
  · simp only [decide_eq_true_eq,Program.value,CacheBook.admit]
  change 16 + 1 + (if decide (a ∈ v.1.used) then 3 else (newMemo w).time (v,a,x)) =
    (addMemo w).time (v,a,x)
  rw [admit_time]
  simp only [decide_eq_true_eq]

theorem admission_time (v : Bk) (a : X) (x : I → K) :
    (admission w ∅ v a x).events.length = if a ∈ v.1.used then 20 else 133 + 156*w.dex.len := by
  rw [(admission_exact w v a x).2]
  change (addMemo w).time (v,a,x) = _
  rw [admit_time,full_clock]
  split <;> omega

theorem receive_time (v : Bk) (j : Memo.Packet I X K) :
    (readPacket w).time (v,j) = 33 + (addMemo w).time (v,j.a,j.x) +
      (addMemo w).time (CacheBook.admit v j.a j.x,j.b,j.y) := by
  change 17 + (addMemo w).time (v,j.a,j.x) + 1 + 12 + 2 +
      (addMemo w).time (CacheBook.admit v j.a j.x,j.b,j.y) + 1 = _
  omega

theorem one_admission (v : Bk) (a : X) (x : I → K) :
    (addMemo w).time (v,a,x) = if a ∈ v.1.used then 20 else 133 + 156*w.dex.len := by
  exact (admission_exact w v a x).2.symm.trans (admission_time w v a x)

/-- Two equal incoming keys cannot cause a second insertion. -/
theorem packet_time (v : Bk) (j : Memo.Packet I X K) :
    (readPacket w).time (v,j) = 33 +
      (if j.a ∈ v.1.used then 20 else 133 + 156*w.dex.len) +
      (if j.b = j.a ∨ j.b ∈ v.1.used then 20 else 133 + 156*w.dex.len) := by
  rw [receive_time,one_admission,one_admission]
  have e : j.b ∈ (CacheBook.admit v j.a j.x).1.used ↔ j.b = j.a ∨ j.b ∈ v.1.used := by
    unfold CacheBook.admit
    split
    next h =>
      exact ⟨Or.inr,fun g => g.elim (fun u => u.symm ▸ h) id⟩
    simp [CacheBook.insert,Memo.add]
  simp only [e]

end
end FastLDMI.Audit.MutableLease
