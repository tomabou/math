import FastLDMI.ReductionAudit.Erasure

/-! # Operand checks follow exactly the chosen control flow -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}

variable {f : A → B} {g : B → C} {u : A → C} {x : A}

theorem primitive {a : Atom o f} (h : permitted L a x) : Safe L (.atom a) x := by
  intro r e
  rw [Annotated]
  exact ⟨e,h⟩

theorem Safe.pair {p : Code o f} {q : Code o u} (a : Safe L p x) (b : Safe L q x) :
    Safe L (p.pair q) x := by
  intro r e
  rw [Annotated]
  rw [Code.Exec] at e
  obtain ⟨u,v,hu,hv,rfl⟩ := e
  exact ⟨u,v,a hu,b hv,rfl⟩

theorem Safe.seq {p : Code o f} {q : Code o g} (a : Safe L p x) (b : Safe L q (f x)) :
    Safe L (p.seq q) x := by
  intro r e
  rw [Annotated]
  rw [Code.Exec] at e
  obtain ⟨u,v,hu,hv,rfl⟩ := e
  refine ⟨u,v,a hu,?_,rfl⟩
  rw [value hu] at hv ⊢
  exact b hv

theorem Safe.cond {j : A → Bool} {k : A → B} {t : Code o j}
    {p : Code o f} {q : Code o k} (d : Safe L t x)
    (a : Safe L p x) (b : Safe L q x) : Safe L (t.cond p q) x := by
  intro r e
  rw [Annotated]
  rw [Code.Exec] at e
  obtain ⟨u,v,hu,hv,rfl⟩ := e
  refine ⟨u,v,d hu,?_,rfl⟩
  split at hv
  next h => rw [if_pos h]; exact a hv
  next h => rw [if_neg h]; exact b hv

theorem Safe.casesOpt {j : A → Option C} {k : A × C → B} {t : Code o j}
    {p : Code o f} {q : Code o k} (d : Safe L t x)
    (a : Safe L p x) (b : ∀ i, Safe L q (x,i)) : Safe L (t.casesOpt p q) x := by
  intro r e
  rw [Annotated]
  rw [Code.Exec] at e
  obtain ⟨u,v,hu,hv,rfl⟩ := e
  refine ⟨u,v,d hu,?_,rfl⟩
  cases h : u.value <;> rw [h] at hv
  · exact a hv
  · exact b _ hv

theorem Safe.casesSum {j : A → C ⊕ D} {k : A × C → B} {l : A × D → B}
    {t : Code o j} {p : Code o k} {q : Code o l} (d : Safe L t x)
    (a : ∀ i, Safe L p (x,i)) (b : ∀ i, Safe L q (x,i)) : Safe L (t.casesSum p q) x := by
  intro r e
  rw [Annotated]
  rw [Code.Exec] at e
  obtain ⟨u,v,hu,hv,rfl⟩ := e
  refine ⟨u,v,d hu,?_,rfl⟩
  cases h : u.value <;> rw [h] at hv
  · exact a _ hv
  · exact b _ hv

theorem Safe.tab {j : A × I → B} {p : Code o j} {d : Axis I} {k : LoopBound d}
    (a : ∀ i, Safe L p (x,i)) : Safe L (.tab d k p) x := by
  intro r e
  rw [Annotated]
  rw [Code.Exec] at e
  obtain ⟨u,v,hu,rfl⟩ := e
  exact ⟨u,v,write_mono (fun i _ h => a i h) hu,rfl⟩

theorem Safe.scan {j : A × B × I → B} {p : Code o f} {q : Code o j}
    {d : Axis I} {k : LoopBound d} {s : Layout K ℚ B}
    (a : Safe L p x) (b : ∀ z i, Safe L q (x,z,i)) : Safe L (.scan d k s p q) x := by
  intro r e
  rw [Annotated]
  rw [Code.Exec] at e
  obtain ⟨u,v,hu,hv,rfl⟩ := e
  exact ⟨u,v,a hu,visit_mono (fun z i _ h => b z i h) hv,rfl⟩

end FastLDMI.ReductionAudit
