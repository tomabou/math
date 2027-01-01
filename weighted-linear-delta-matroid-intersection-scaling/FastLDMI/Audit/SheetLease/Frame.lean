import FastLDMI.Audit.SheetLease.Commit
import FastLDMI.Audit.CallTree.Origins

/-! # The two register stores and invocation marks of the installed command -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.SheetLease
open Arbor Tier
open PrivateBatch (paid)
noncomputable section
set_option maxHeartbeats 46000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 2600

open Global Subcalls
variable {m i : ℕ} {K : Type} [Field K] [DecidableEq K]
abbrev Branches (m i : ℕ) := Axes (CallTree.Tips m i) (Fin i)
abbrev Requests (m i : ℕ) (K : Type) := List (Job (Branches m i) (Branches m i ⊕ Branches m i) K)
abbrev Probe (m i : ℕ) (K : Type) := Service (Branches m i) (Branches m i ⊕ Branches m i) K
abbrev Mem (m i : ℕ) (K : Type) := CallTree.Archive m i K
abbrev Marker (m i : ℕ) := Numeric.Request (CallTree.Tips m i) (Fin m)
abbrev Grid (m i : ℕ) := Numeric.HeapTree (Numeric.Entry.Code.width m i) m


open Global.Action
variable {p : Bank m i K} {r y : Raw.Page m i K} {u : Mem m i K}
    {B : Grid m i} {q : Marker m i} {k : ℕ}

def framed (r : Raw.Page m i K) (x : Mem m i K) (l : Tape) :=
  Subcalls.eval (commit r) ++ units [.store] ++ l ++ units [.store] ++ Subcalls.eval (commit (output r x))

def invoke (r : Raw.Page m i K) (L : ℕ) (l : Tape) :=
  Subcalls.eval (Pulse.join r.mem L) ++ units [.jump] ++ l ++ units [.jump]

def Captures {A : Type} (a : Action A) (s : A → Requests m i K → Tape → Prop) :=
  ∀ ⦃x k⦄, a x k ↔ ∃ j l, s x j l ∧ elapsed l = k

theorem framed_cost (r : Raw.Page m i K) (x : Mem m i K) (l : Tape) :
    elapsed (framed r x l) =
      (commit r).time + 1 + (elapsed l + 1 + (commit (output r x)).time) := by
  simp only [framed,append,count_eval,count_units,List.length_cons,List.length_nil]
  omega

theorem invoke_cost (r : Raw.Page m i K) (L : ℕ) (l : Tape) :
    elapsed (invoke r L l) = (Pulse.join r.mem L).time + 1 + elapsed l + 1 := by
  simp only [invoke,append,count_eval,count_units,List.length_cons,List.length_nil]

def Frame (s : Mem m i K → Requests m i K → Tape → Prop) (r : Raw.Page m i K)
    (y : Raw.Page m i K) (j : Requests m i K) (l : Tape) :=
  ∃ x f, s x j f ∧ y = (commit (output r x)).val ∧ l = framed r x f

theorem through {a : Action (Mem m i K)} {s : Mem m i K → Requests m i K → Tape → Prop}
    (b : Global.command p B r q = chain a (fun x => calcOn (commit (output r x))))
    (h : Captures a s) : Captures (Global.execute p B r q) (Frame s r) := by
  intro y k
  constructor
  · rintro ⟨_,_,_,⟨rfl,rfl⟩,d,rfl⟩
    change Global.command p B r q _ _ at d
    rw [b] at d
    obtain ⟨x,t,w,e,⟨rfl,rfl⟩,rfl⟩ := d
    obtain ⟨_,_,u,rfl⟩ := (h (x:=x) (k:=t)).mp e
    exact ⟨_,_,⟨_,_,u,rfl,rfl⟩,framed_cost _ _ _⟩
  · rintro ⟨j,_,⟨x,f,u,rfl,rfl⟩,rfl⟩
    rw [framed_cost]
    refine ⟨r,_,_,⟨rfl,rfl⟩,?_,rfl⟩
    change Global.command p B r q _ _
    rw [b]
    exact ⟨x,_,_,(h (x:=x) (k:=elapsed f)).mpr ⟨_,_,u,rfl⟩,⟨rfl,rfl⟩,rfl⟩


end
end FastLDMI.Audit.SheetLease
