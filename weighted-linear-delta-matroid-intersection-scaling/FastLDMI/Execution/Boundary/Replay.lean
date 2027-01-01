import FastLDMI.Execution.Boundary.Block

/-! # Conservation of service calls and nonlocal instructions in order -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 380000

variable {A B K : Type} {m i : ℕ} [Field K] [DecidableEq K]
variable {p : Bank m i K}

omit [Field K] [DecidableEq K] in
theorem instructions (s : Tape m i K) :
    (s.map Op.instruction).filterMap call = [] ∧
    (s.map Op.instruction).filterMap basic = [] := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih =>
    simpa only [List.map_cons,List.filterMap_cons,call,basic] using ih

theorem Block.projections {e : Piece} {t : Stream m i K} (b : Block p e t) :
    t.filterMap call = jobs [e] ∧ t.filterMap basic = units [e] := by
  cases b with
  | unit h =>
    cases e <;> simp [simple] at h
    all_goals subst_vars; exact ⟨rfl,rfl⟩
  | localRun h => exact instructions _
  | service _ _ => exact ⟨rfl,rfl⟩

inductive Replay (p : Bank m i K) : List Piece → Stream m i K → Prop where
  | nil : Replay p [] []
  | cons {e : Piece} {l : List Piece} {s t : Stream m i K} :
      Block p e s → Replay p l t → Replay p (e::l) (s ++ t)

variable {l : List Piece} {t : Stream m i K}

theorem replay (a : Recognized (Origin p) l)
    (b : ∀ e ∈ l, e.named (Service p)) : ∃ u, Replay p l u := by
  induction l with
  | nil => exact ⟨_,.nil⟩
  | cons e l ih =>
    obtain ⟨s,x⟩ := block (a e List.mem_cons_self) (b e List.mem_cons_self)
    obtain ⟨t,y⟩ := ih (fun z h => a z (List.mem_cons_of_mem _ h))
      (fun z h => b z (List.mem_cons_of_mem _ h))
    exact ⟨_,.cons x y⟩

theorem total_append (s t : Stream m i K) :
    total p (s ++ t) = total p s + total p t := by simp [total]

theorem Replay.exact (h : Replay p l t) : total p t = duration l := by
  induction h with
  | nil => rfl
  | cons b _ ih =>
    rw [total_append,b.exact,ih]
    rfl

theorem Replay.projections (h : Replay p l t) :
    t.filterMap call = jobs l ∧ t.filterMap basic = units l := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons e l s t b _ ih =>
    rw [List.filterMap_append,List.filterMap_append,b.projections.1,
      b.projections.2,ih.1,ih.2]
    change _ = jobs ([e] ++ l) ∧ _ = units ([e] ++ l)
    simp only [jobs,units,List.filterMap_append,and_self]

end
end FastLDMI.Boundary
