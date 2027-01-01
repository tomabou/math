import FastLDMI.Audit.DemandTrace.Bind

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Arbor Global.Finder HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} {n : ℕ} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

def keep : Item T I K → Bool
  | .scalar _ => false
  | _ => true

def calls (p : Path T I K) := p.filter keep

def count (p : Path T I K) := (p.filter (fun i => !(keep i))).length

theorem split (c : Device T I K n) (p : Path T I K) :
    units c p = count p + units c (calls p) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    cases i <;> simp only [units,calls,count,List.filter_cons,List.map_cons,List.sum_cons,
      keep,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,
      List.length_cons,ticks] at ih ⊢ <;> omega

theorem bill (c : Device T I K n) (q : Run T I K A) (v : Pulse A) (h : Exact c q v) :
    q.value = v.val ∧ v.time = count q.path + units c (calls q.path) :=
  ⟨h.1,h.2.symm.trans (split c q.path)⟩

theorem calls_append (p q : Path T I K) : calls (p ++ q) = calls p ++ calls q := by
  simp [calls]

theorem calls_basic (l : List Steps.Event) : calls (basic l : Path T I K) = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

variable {c : Device T I K n} {p : Pulse A} {f : A → Pulse B}

theorem calls_local (a : Replay p) :
    calls (localStep c a).run.path = [] := calls_basic _

theorem calls_chain (a : Report c p) (b : ∀ x, Report c (f x)) :
    calls (chain a b).run.path = calls a.run.path ++ calls (b p.val).run.path := by
  dsimp only [chain]
  rw [calls_append,calls_append,calls_basic,List.append_nil,a.ok.1]

theorem calls_after (a : Replay p) (b : ∀ x, Report c (f x)) :
    calls (after a b).run.path = calls (b p.val).run.path := by
  rw [after,calls_chain,calls_local,List.nil_append]

end
end FastLDMI.Audit.DemandTrace
