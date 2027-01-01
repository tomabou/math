import FastLDMI.Audit.Field.Integral

/-! Exclusion of halving and inversion holds on the concrete trace,
including every pass through each inner loop. -/
namespace FastLDMI.Audit.FieldCheck
open LDMI

variable {K W I A B : Type} {o : Ops K W} {d : Axis I}

def plain (r : Execution A) := Event.half ∉ r.trace ∧ Event.inverse ∉ r.trace

theorem dimensions (k : LoopBound d) : plain k.evaluate := by
  change Event.half ∉ [Event.read,.scaleIndex,.read,.scaleIndex,.addIndex,.read,
    .scaleIndex,.addIndex,.addIndex] ∧ Event.inverse ∉ [Event.read,.scaleIndex,.read,
    .scaleIndex,.addIndex,.read,.scaleIndex,.addIndex,.addIndex]
  decide

theorem atoms {f : A → B} {p : Atom o f} (h : simple p.control = true)
    {x : A} {r : Execution B} (e : p.Fires x r) : plain r := by
  rw [Atom.fires_iff] at e
  subst r
  cases p <;> first | contradiction | simp [plain,Atom.fire,Execution.single]

theorem writes {step : I → Execution B → Prop} {w : I → B} {l : List I}
    {r : Execution Unit} (h : ∀ i y, step i y → plain y) (e : Writes step w l r) : plain r := by
  induction l generalizing r with
  | nil =>
    rw [Writes] at e
    subst r
    simp [plain,Execution.stop]
  | cons i l ih =>
    rw [Writes] at e
    obtain ⟨a,t,v,_,u,rfl⟩ := e
    obtain ⟨l₁,l₂⟩ := h _ _ v
    obtain ⟨r₁,r₂⟩ := ih u
    simp [plain,Execution.write,l₁,l₂,r₁,r₂]

theorem visits {step : B → I → Execution B → Prop} {b : B} {l : List I}
    {r : Execution B} (h : ∀ v i y, step v i y → plain y) (e : Visits step l b r) :
    plain r := by
  induction l generalizing b r with
  | nil =>
    rw [Visits] at e
    subst r
    simp [plain,Execution.stop]
  | cons i l ih =>
    rw [Visits] at e
    obtain ⟨a,t,v,u,rfl⟩ := e
    obtain ⟨l₁,l₂⟩ := h _ _ _ v
    obtain ⟨r₁,r₂⟩ := ih u
    simp [plain,Execution.next,l₁,l₂,r₁,r₂]

end FastLDMI.Audit.FieldCheck
