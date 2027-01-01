import FastLDMI.Execution.Recording.Pairing

/-! # Finite range descriptions -/

open LDMI
namespace FastLDMI.Recording
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 5100
set_option maxHeartbeats 520000
set_option linter.unusedSectionVars false

universe u v
variable {K V W T I : Type} {A : Type u} {B : Type v} {n m i : ℕ}

instance : Layout K Coefficients :=
  retype K (fun c : Coefficients => (c.publicSize,c.leftSize,c.rightSize,c.extra))
    (by rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩; simp)

def axis (K : Type) : {V : Type} → Axis V → Datum K
  | _,.fin n e => .pair .empty (record K (n,e))
  | _,.sum a b => .pair .on (.pair (axis K a) (axis K b))

theorem axis_match (a : Axis V) :
    ∀ {W : Type} (b : Axis W), axis K a = axis K b → (⟨V,a⟩ : Σ I, Axis I) = ⟨W,b⟩ := by
  induction a with
  | fin n e =>
    intro W b h
    cases b with
    | fin m w =>
      have p : (n,e) = (m,w) := faithful (Datum.pair.inj h).2
      cases p
      rfl
    | sum => cases (Datum.pair.inj h).1
  | sum a b l r =>
    intro W c h
    cases c with
    | fin => cases (Datum.pair.inj h).1
    | sum d t =>
      obtain ⟨j,k⟩ := Datum.pair.inj (Datum.pair.inj h).2
      cases l d j
      cases r t k
      rfl

instance : Layout K (Axis V) where
  write := axis K
  faithful := by
    intro a b h
    exact eq_of_heq (Sigma.mk.inj (axis_match a b h)).2

end
end FastLDMI.Recording
