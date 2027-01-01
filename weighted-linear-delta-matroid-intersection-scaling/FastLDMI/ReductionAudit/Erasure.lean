import FastLDMI.ReductionAudit.Semantics

/-! # Erase the operand conditions, preserving even the peak field -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}

theorem write_mono {P Q : I → Execution B → Prop}
    (h : ∀ i r, P i r → Q i r) {f : I → B} {l : List I}
    {r : Execution Unit} (e : Writes P f l r) : Writes Q f l r := by
  induction l generalizing r with
  | nil => exact e
  | cons i l ih =>
    rw [Writes] at e ⊢
    obtain ⟨a,t,u,y,v,rfl⟩ := e
    exact ⟨a,t,h _ _ u,y,ih v,rfl⟩

theorem visit_mono {P Q : B → I → Execution B → Prop}
    (h : ∀ b i r, P b i r → Q b i r) {b : B} {l : List I}
    {r : Execution B} (e : Visits P l b r) : Visits Q l b r := by
  induction l generalizing r b with
  | nil => exact e
  | cons i l ih =>
    rw [Visits] at e ⊢
    obtain ⟨a,t,u,v,rfl⟩ := e
    exact ⟨a,t,h _ _ _ u,ih v,rfl⟩

theorem erase {f : A → B} {p : Code o f} {x : A} {r : Execution B}
    (e : Annotated L p x r) : p.Exec x r := by
  induction p with
  | atom a => rw [Annotated] at e; rw [Code.Exec]; exact e.1
  | reciprocal => exact e
  | pair a b ia ib | seq a b ia ib =>
    rw [Annotated] at e
    rw [Code.Exec]
    obtain ⟨u,v,hu,hv,rfl⟩ := e
    exact ⟨u,v,ia hu,ib hv,rfl⟩
  | cond t a b it ia ib =>
    rw [Annotated] at e
    rw [Code.Exec]
    obtain ⟨u,v,hu,hv,rfl⟩ := e
    refine ⟨u,v,it hu,?_,rfl⟩
    split at hv
    next h => rw [if_pos h]; exact ia hv
    next h => rw [if_neg h]; exact ib hv
  | casesOpt t a b it ia ib | casesSum t a b it ia ib =>
    rw [Annotated] at e
    rw [Code.Exec]
    obtain ⟨u,v,hu,hv,rfl⟩ := e
    refine ⟨u,v,it hu,?_,rfl⟩
    cases h : u.value <;> rw [h] at hv
    · exact ia hv
    · exact ib hv
  | tab d k a ia =>
    rw [Annotated] at e
    rw [Code.Exec]
    obtain ⟨u,v,h,rfl⟩ := e
    exact ⟨u,v,write_mono (fun _ _ g => ia g) h,rfl⟩
  | scan d k s a b ia ib =>
    rw [Annotated] at e
    rw [Code.Exec]
    obtain ⟨u,v,hu,hv,rfl⟩ := e
    exact ⟨u,v,ia hu,visit_mono (fun _ _ _ g => ib g) hv,rfl⟩

theorem Safe.iff {f : A → B} {p : Code o f} {x : A} (h : Safe L p x) (r : Execution B) :
    Annotated L p x r ↔ p.Exec x r := ⟨erase,fun e => h e⟩

end FastLDMI.ReductionAudit
