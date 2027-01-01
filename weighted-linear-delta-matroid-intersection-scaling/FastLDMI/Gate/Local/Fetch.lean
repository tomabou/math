import FastLDMI.Gate.Local.Exact
import FastLDMI.Audit.Calls.Cove
import FastLDMI.Audit.Calls.Brook

/-! # Finite fetches require only the in-range domain of the stored code

An arbitrary selection mask is allowed. Every index produced by the
charged `TF.seek` is in range for its own entry, even for a selection
that is not known to be the solution of a local problem.
-/
open Matrix Finset LDMI
namespace FastLDMI.Gate.Local
open Arms TJ TJ.Loom Audit.Calls
noncomputable section

variable {V K : Type} {E : TF.Engine V K} {U : List (TF.Entry V K)}
  {a n c : ℕ}

structure Readable (E : TF.Engine V K) : Prop where
  det : TF.Unique E
  fetch : ∀ i, i < E.width → ∃ s t, E.fetch i s t

theorem readable [Fintype V] [DecidableEq V] [Field K] {F : TF.Book V K n} (d : TF.Unique E) (h : TF.Good E F c) :
    Readable E := by
  refine ⟨d,fun i j => ?_⟩
  rw [h.size] at j
  exact h.exists_fetch ⟨i,j⟩

theorem collect (u : ∀ e ∈ U, Readable e.api) (S : Finset (Fin a)) (l : ℕ) :
    ∃ s t, TF.Collect S l U s t := by
  induction U generalizing l with
  | nil => exact ⟨_,_,.nil⟩
  | cons e U ih =>
    obtain ⟨s,t,h⟩ := ih (fun w j => u w (.tail _ j)) (l+(e.api.width+1))
    cases y : (TF.seek S l e.api.width e.api.width).result with
    | none => exact ⟨_,_,.skip y h⟩
    | some i =>
      obtain ⟨q,m,r⟩ := (u e (.head _)).fetch i (TF.seek_some y).1
      exact ⟨_,_,.take y r h⟩

variable [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]

theorem cove_list (u : ∀ e ∈ U, Readable e.api) (S : Finset (Fin a)) :
    Linked (Cove.collect U) S 0 pass (Cove.list U S) := by
  obtain ⟨s,t,h⟩ := collect u S 0
  exact Linked.direct (p:=Cove.collect U) (x:=S) (Cove.collect_det _) []
    ⟨s,t,fun e j => (u e j).det,h⟩

theorem cove_leaf (p : V) {o : Many.Extended.Reply V K} (d : o.fetch.Deterministic)
    (u : ∀ i, i < o.width → ∃ s t, o.fetch i s t) (i : Fin n) (j : i.val < o.width) :
    Linked (Cove.fetch o) i.val 0 pass (Cove.leaf p o i) := by
  obtain ⟨s,t,h⟩ := u _ j
  exact Linked.direct (p:=Cove.fetch o) (x:=i.val) (Cove.fetch_det _) ([],p) ⟨s,t,d,h⟩

theorem brook_support (d : Axis V) {o : TJ.Extended.Reply V K}
    (u : Readable o.api) (i : Fin n) (j : i.val < o.api.width) :
    Linked (Brook.graph o) i.val 4 (follow (Cove.lists d)) (Brook.support d o i ()) := by
  obtain ⟨s,t,h⟩ := u.fetch _ j
  refine Linked.through (p:=Brook.graph o) (x:=i.val) (Brook.det _) []
    ⟨s,t,u.det,h⟩ (Cove.lists d) rfl ?_
  simp only [Brook.support,Pulse.bind_time,Pulse.ref_time]
  omega

end
end FastLDMI.Gate.Local
