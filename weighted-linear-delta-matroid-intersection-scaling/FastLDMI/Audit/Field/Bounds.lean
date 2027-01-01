import FastLDMI.Audit.Field.Lengths

/-! Every loop in both arms of each conditional, including loops of
length zero, has an implementation using only the three input sizes. -/
namespace FastLDMI.Audit.FieldCheck
open LDMI

variable {K W A B : Type} {o : Ops K W} {f : A → B} {D : Dimensions} {L : ℕ}

def bounded (D : Dimensions) {A B : Type} {f : A → B} (p : Code o f) : Prop :=
  match p with
  | .atom _ | .reciprocal => True
  | .pair u v | .seq u v => bounded D u ∧ bounded D v
  | .cond c u v | .casesOpt c u v | .casesSum c u v =>
    bounded D c ∧ bounded D u ∧ bounded D v
  | .tab _ k p => realized D k ∧ bounded D p
  | .scan _ k _ u p => realized D k ∧ bounded D u ∧ bounded D p

theorem of_short (b : Bool) {p : Code o f} (v : p.short (expand D b) L) :
    bounded D p := by
  induction p with
  | atom | reciprocal => trivial
  | pair _ _ iu iv | seq _ _ iu iv =>
    obtain ⟨l,r⟩ := v
    exact ⟨iu l,iv r⟩
  | cond _ _ _ ic iu iv | casesOpt _ _ _ ic iu iv | casesSum _ _ _ ic iu iv =>
    obtain ⟨c,l,r⟩ := v
    exact ⟨ic c,iu l,iv r⟩
  | tab _ k _ ih =>
    obtain ⟨g,_,u⟩ := v
    exact ⟨unshift k b g,ih u⟩
  | scan _ k _ _ _ iu iv =>
    obtain ⟨g,_,u,v⟩ := v
    exact ⟨unshift k b g,iu u,iv v⟩

end FastLDMI.Audit.FieldCheck
