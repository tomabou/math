import RArrays

/-!
# Using witnesses without computing them

A stored word may certify that some underlying vector has a given
property. Extend the family of environments by all possible witnesses.
A reader built uniformly on that family works on the original family.
The choice of a witness occurs only in the proof of the reader.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed

def Reads.unpack {E : Type} {γ : Env E} {X : E → Type}
    {R : ∀ w, Image (X w)} {Q : ∀ w, X w → Prop} {P : E → Word → Prop}
    (h : Reads γ (fun w d => ∃ x, R w x d ∧ Q w x))
    (f : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
      ∀ (x : ∀ j, X (σ j)), Reads δ (fun j => R (σ j) (x j)) →
        (∀ j, Q (σ j) (x j)) → Reads δ (fun j => P (σ j))) :
    Reads γ P := by
  obtain ⟨t,ht⟩ := h
  let D := Σ w, { x : X w // R w x (t.eval (γ w)) ∧ Q w x }
  let δ : Env D := fun j => γ j.1
  have s : Pull γ δ Sigma.fst := ⟨.arg,fun _ => rfl⟩
  obtain ⟨u,hu⟩ := f s (fun j => j.2.val) ⟨t,fun j => j.2.property.1⟩
    (fun j => j.2.property.2)
  refine ⟨u,fun w => ?_⟩
  obtain ⟨x,hx⟩ := ht w
  exact hu ⟨w,⟨x,hx⟩⟩

end SymbolicRank.Indexed
