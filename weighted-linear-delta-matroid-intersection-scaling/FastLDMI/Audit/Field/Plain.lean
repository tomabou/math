import FastLDMI.Audit.Field.Events

/-! Match the syntax check with every possible execution. -/
namespace FastLDMI.Audit.FieldCheck
open LDMI

variable {K W I A B : Type} {o : Ops K W} {d : Axis I}

theorem trace {f : A → B} {p : Code o f} (h : simple p.control = true)
    {x : A} {r : Execution B} (e : p.Exec x r) : plain r := by
  induction p with
  | atom => exact atoms h e
  | reciprocal => contradiction
  | pair a b ia ib =>
    rw [Code.Exec] at e
    obtain ⟨u,v,gu,gv,rfl⟩ := e
    rw [Code.control,simple,Bool.and_eq_true] at h
    obtain ⟨l₁,l₂⟩ := ia h.1 gu
    obtain ⟨r₁,r₂⟩ := ib h.2 gv
    simp [plain,Execution.pair,l₁,l₂,r₁,r₂]
  | seq a b ia ib =>
    rw [Code.Exec] at e
    obtain ⟨u,v,gu,gv,rfl⟩ := e
    rw [Code.control,simple,Bool.and_eq_true] at h
    obtain ⟨l₁,l₂⟩ := ia h.1 gu
    obtain ⟨r₁,r₂⟩ := ib h.2 gv
    simp [plain,Execution.seq,l₁,l₂,r₁,r₂]
  | cond c a b ic ia ib =>
    rw [Code.Exec] at e
    obtain ⟨u,v,gu,gv,rfl⟩ := e
    simp only [Code.control,simple,Bool.and_eq_true] at h
    obtain ⟨l₁,l₂⟩ := ic h.1.1 gu
    have p : plain v := by
      split at gv
      · exact ia h.1.2 gv
      · exact ib h.2 gv
    simp [plain,Execution.branch,l₁,l₂,p.1,p.2]
  | casesOpt c a b ic ia ib =>
    rw [Code.Exec] at e
    obtain ⟨u,v,gu,gv,rfl⟩ := e
    simp only [Code.control,simple,Bool.and_eq_true] at h
    obtain ⟨l₁,l₂⟩ := ic h.1.1 gu
    have p : plain v := by
      cases g : u.value <;> rw [g] at gv
      · exact ia h.1.2 gv
      · exact ib h.2 gv
    simp [plain,Execution.casesTag,l₁,l₂,p.1,p.2]
  | casesSum c a b ic ia ib =>
    rw [Code.Exec] at e
    obtain ⟨u,v,gu,gv,rfl⟩ := e
    simp only [Code.control,simple,Bool.and_eq_true] at h
    obtain ⟨l₁,l₂⟩ := ic h.1.1 gu
    have p : plain v := by
      cases g : u.value <;> rw [g] at gv
      · exact ia h.1.2 gv
      · exact ib h.2 gv
    simp [plain,Execution.casesTag,l₁,l₂,p.1,p.2]
  | tab d k c ic =>
    rw [Code.Exec] at e
    obtain ⟨w,t,u,rfl⟩ := e
    rw [Code.control,simple] at h
    obtain ⟨l₁,l₂⟩ := dimensions k
    obtain ⟨r₁,r₂⟩ := writes (fun _ _ g => ic h g) u
    simp [plain,Execution.tab,l₁,l₂,r₁,r₂]
  | scan d k s a c ia ic =>
    rw [Code.Exec] at e
    obtain ⟨u,v,w,g,rfl⟩ := e
    rw [Code.control,simple,Bool.and_eq_true] at h
    obtain ⟨l₁,l₂⟩ := dimensions k
    obtain ⟨r₁,r₂⟩ := ia h.1 w
    obtain ⟨t₁,t₂⟩ := visits (fun _ _ _ e => ic h.2 e) g
    simp [plain,Execution.scan,l₁,l₂,r₁,r₂,t₁,t₂]

end FastLDMI.Audit.FieldCheck
