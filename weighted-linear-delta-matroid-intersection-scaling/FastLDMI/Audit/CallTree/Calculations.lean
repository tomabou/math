import FastLDMI.Audit.CallTree.Fragment

/-! # Tracing the provenance of every calculation in a replay -/

namespace FastLDMI.CallTree
open Numeric.Machine Global
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3000
variable {A B C : Type} {r : Action A}


abbrev Catalogue := {U : Type} → Pulse U → Prop

def Piece.recognized (a : Catalogue) : Piece → Prop
  | .calc q => a q
  | _ => True

def Recognized (a : Catalogue) (l : List Piece) := ∀ e ∈ l, Piece.recognized a e

theorem recognized_append {a : Catalogue} {l i : List Piece}
    (p : Recognized a l) (q : Recognized a i) : Recognized a (l ++ i) := by
  intro e h
  rcases List.mem_append.mp h with h | h
  · exact p e h
  · exact q e h

namespace Plan

def listed {A : Type} {r : Action A} (m : Plan r) (a : Catalogue) : Prop :=
  match m with
  | .calc q => a q
  | .number _ q => a q
  | .invoke _ q => a q
  | .chain p q => p.listed a ∧ ∀ x, (q x).listed a
  | .branch _ p q => p.listed a ∧ q.listed a
  | .decode _ p => ∀ x, (p x).listed a

theorem recognized (m : Plan r) {a : Catalogue} (u : m.listed a)
    {y : A} {i : List Piece} (h : m.performs y i) : Recognized a i := by
  induction m generalizing i with
  | «calc» q =>
    rw [performs] at h
    obtain ⟨_,rfl⟩ := h
    rw [listed] at u
    simp [Recognized,Piece.recognized,u]
  | number p q =>
    rw [performs] at h
    obtain ⟨_,rfl⟩ := h
    rw [listed] at u
    apply recognized_append
    · simp [Recognized,Piece.recognized,u]
    · intro e d
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp d
      exact trivial
  | invoke op q =>
    rw [performs] at h
    obtain ⟨e,_,rfl⟩ := h
    rw [listed] at u
    simp [Recognized,Piece.recognized,u]
  | chain p q ih jh =>
    rw [performs] at h
    obtain ⟨x,l,b,d,e,rfl⟩ := h
    rw [listed] at u
    exact recognized_append (recognized_append (ih u.1 d)
      (by simp [Recognized,Piece.recognized])) (jh x (u.2 x) e)
  | branch v p q ih jh =>
    rw [performs] at h
    obtain ⟨i,e,rfl⟩ := h
    rw [listed] at u
    apply recognized_append
    · simp [Recognized,Piece.recognized]
    cases v
    · exact jh u.2 e
    · exact ih u.1 e
  | decode o p ih =>
    rw [performs] at h
    obtain ⟨x,i,_,e,rfl⟩ := h
    rw [listed] at u
    exact recognized_append (by simp [Recognized,Piece.recognized]) (ih x (u x) e)

end Plan

end
end FastLDMI.CallTree
