import FastLDMI.Audit.MutableLease.Events

/-! # Exact observation of both the result and the program's total clock -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Steps Micro
noncomputable section
set_option maxHeartbeats 140000


open Blocking.Route
variable {A X I K : Type}
    [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] (w : Zone I X K)

omit [Fintype I] in
theorem copy_exact {b : Evaluation (X → A)} {u : Evaluation X} {v : Evaluation A}
    {r : X → A} {a : X} {x : A} {s t m : ℕ}
    (h : b.Emits r s) (e : u.Emits a t) (j : v.Emits x m) :
    (copy w b u v).Emits (Function.update r a x)
      ((s + (t + m + 2) + 2) + (putCode K w.dex).time (r,a,x) + 1) := by
  apply Evaluation.Emits.compose (h.paired (e.paired j))
  exact micro_exact _ _

omit [Fintype I] in
theorem mark_exact {b : Evaluation (Finset X)} {u : Evaluation X}
    {r : Finset X} {a : X} {s t : ℕ}
    (h : b.Emits r s) (e : u.Emits a t) :
    (mark w b u).Emits (insert a r)
      ((s + t + 2) + (setCode K w.dex).time (r,a) + 1) := by
  apply Evaluation.Emits.compose (h.paired e)
  exact micro_exact _ _

theorem shelf_exact (b : Memo X I K) (a : X) (x : I → K) :
    (shelf w (b,a,x)).Emits (b.add a x) ((addCell w).time (b,a,x)) := by
  let p := arg (b,a,x)
  let m := left p
  let i := left (right p)
  have h : i.Emits a 5 := ⟨rfl,rfl⟩
  have u : (m.compose fun s => ⟨s.used,[.load]⟩).Emits b.used 5 := ⟨rfl,rfl⟩
  have v : (m.compose fun s => ⟨s.val,[.load]⟩).Emits b.val 5 := ⟨rfl,rfl⟩
  have k : (m.compose fun s => ⟨s.key,[.load]⟩).Emits b.key 5 := ⟨rfl,rfl⟩
  have z : (m.compose fun s => ⟨s.mask,[.load]⟩).Emits b.mask 5 := ⟨rfl,rfl⟩
  have g : (right (right p)).Emits x 5 := ⟨rfl,rfl⟩
  have emp : (⟨∅,[.load]⟩ : Evaluation (Finset I)).Emits ∅ 1 := ⟨rfl,rfl⟩
  have q := (mark_exact w u h).paired ((copy_exact w v h g).paired
    ((copy_exact w k h h).paired (copy_exact w z h emp)))
  have t : ∀ c : Shelf X I K,
      (pack c).Emits (Memo.mk c.1 c.2.1 c.2.2.1 c.2.2.2) 11 := fun _ => ⟨rfl,rfl⟩
  exact q.compose (q:=pack) (t _)

theorem write_exact (b : CacheBook I X K) (a : X) (x : I → K) :
    (write w b a x).Emits ((newMemo w).run (b,a,x)).value
      ((newMemo w).run (b,a,x)).cost := by
  let q := arg (b,a,x)
  have m : (left (left q)).Emits b.1 5 := ⟨rfl,rfl⟩
  have d : (right q).Emits (a,x) 3 := ⟨rfl,rfl⟩
  have l : (right (left q)).Emits b.2 5 := ⟨rfl,rfl⟩
  have h : (left (right q)).Emits a 5 := ⟨rfl,rfl⟩
  have z : (⟨none,[.literal]⟩ : Evaluation (Option I)).Emits none 1 := ⟨rfl,rfl⟩
  exact ((m.paired d).compose (q:=shelf w) (shelf_exact w _ _ _)).paired
    (copy_exact w l h z)

end
end FastLDMI.Audit.MutableLease
