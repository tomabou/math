import WLMI.SetupHeight.Retry

/-! # Composing raw operand estimates through the actual trial interfaces -/
noncomputable section
namespace WLMI.Setup
open Twin History WeightBits BodyHeight LV PivotBits.TraceCheck
variable {k m n r l : ℕ} {Ω Γ X Y Z U : Type} {x : V}
  {I : Link X X} {J : Link Y Y}

theorem safe_pre {f : U → X} (a : Model.Build ℚ f m)
    {p : LV.Program ℚ X (Option Y) Ω} (ha : OK k (tree a.program) x)
    (h : SafeShape k (code p) (out (tree a.program) x)) :
    SafeShape k (code (pre a p)) x := by
  intro ξ
  apply PivotBits.TraceCheck.seq
  · apply PivotBits.TraceCheck.pair
    · apply PivotBits.TraceCheck.seq
      · exact free rfl
      · exact ha
    · exact free rfl
  · change OK k _ (out (.pair (.seq (.atom .fst) (tree a.program)) (.atom .snd)) _)
    rw [out_pair,out_seq,out_atom,out_atom]
    exact h ξ

theorem safe_duo {g : Y × Z → U} (a : Model.Build ℚ g m)
    {p : LV.Program ℚ X (Option Y) Ω} {q : LV.Program ℚ X (Option Z) Γ}
    (ha : PivotBits.TraceCheck.plain (tree (LV.combineCode a).program) = true)
    (h : SafeShape k (code p) x) (j : SafeShape k (code q) x) :
    SafeShape k (code (duo a p q)) x := by
  intro ξ
  apply PivotBits.TraceCheck.seq
  · apply PivotBits.TraceCheck.pair
    · apply PivotBits.TraceCheck.seq
      · exact free rfl
      · exact h ξ.1
    · apply PivotBits.TraceCheck.seq
      · exact free rfl
      · exact j ξ.2
  · exact free ha

theorem safe_shared (s : Source Γ)
    {p : LV.Program ℚ (X × Γ) (Option Y) Ω}
    (h : ∀ ξ : (draw s).Space, SafeShape k (code p) (.prod x ((draw s).load ξ))) :
    SafeShape k (code (shared s p)) x := by
  intro ξ
  apply PivotBits.TraceCheck.seq
  · exact free rfl
  · exact h ξ.1 ξ.2

theorem safe_merge {p : LV.Program ℚ X (Option Y) Ω}
    {q : LV.Program ℚ X (Option Y) Γ}
    (h : SafeShape k (code p) x) (j : SafeShape k (code q) x) :
    SafeShape k (code (merge p q)) x := by
  intro ξ
  apply PivotBits.TraceCheck.opt
  · apply PivotBits.TraceCheck.seq
    · exact free rfl
    · exact h ξ.1
  · apply PivotBits.TraceCheck.seq
    · exact free rfl
    · exact j ξ.2
  · intro _ _
    exact free rfl

theorem safe_alarm {c : Twin.Tree} (h : OK k c x) (t : ℕ) : OK k (.alarm t c) x := by
  intro e he
  unfold ev at he
  rw [observe,ev_delay,events_bind,Journal.events,List.append_nil] at he
  obtain ⟨r,hr⟩ := watched (observe c x) t
  apply h e
  unfold ev
  rw [hr]
  exact List.mem_append_left r he

theorem alarm_result {c : Twin.Tree} {t : ℕ} {y : V}
    (h : (out (.alarm t c) x).maybe = some y) : y = out c x := by
  unfold out at h ⊢
  rw [observe,out_delay,result_bind,Journal.erase_watch,Model.Log.eval_watch] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

end WLMI.Setup
