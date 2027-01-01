import FastLDMI.Audit.CallTree.Limits

/-! # Every realized list obeys its syntactic invocation bound -/

namespace FastLDMI.CallTree
open Numeric.Machine Global
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3000
variable {A B C : Type} {r : Action A}


namespace Plan

theorem within (m : Plan r) {a : Menu} {k : ℕ} (u : m.permits a k)
    {y : A} {i : List Piece} (h : m.performs y i) : Within a k i := by
  induction m generalizing i k with
  | «calc» q =>
    rw [performs] at h
    obtain ⟨_,rfl⟩ := h
    exact (Within.scalar a q).weaken (Nat.zero_le _)
  | number p q =>
    rw [performs] at h
    obtain ⟨_,rfl⟩ := h
    have e := (Within.scalar a q).append (Within.step a .jump)
    exact (e.append (Within.steps a _)).weaken (Nat.zero_le _)
  | invoke op q =>
    rw [performs] at h
    obtain ⟨e,_,rfl⟩ := h
    rw [permits] at u
    have f := (Within.scalar a q).append (Within.step a .jump)
    have g := (Within.paid (a:=a) u.1 e).append (Within.step a .jump)
    exact (f.append g).weaken u.2
  | chain p q ih jh =>
    rw [performs] at h
    obtain ⟨x,l,b,d,e,rfl⟩ := h
    rw [permits] at u
    obtain ⟨_,_,k,r,s⟩ := u
    exact (((ih r d).append (Within.step a .store)).append (jh x (s x) e)).weaken k
  | branch v p q ih jh =>
    rw [performs] at h
    obtain ⟨i,e,rfl⟩ := h
    rw [permits] at u
    have test := (Within.step a .load).append (Within.step a .branch)
    have b : Within a k i := by
      cases v
      · exact jh u.2 e
      · exact ih u.1 e
    exact (test.append b).weaken (Nat.zero_add k).le
  | decode o p ih =>
    rw [performs] at h
    obtain ⟨x,i,_,e,rfl⟩ := h
    rw [permits] at u
    have test := ((Within.step a .tag).append (Within.step a .branch)).append
      (Within.step a .load)
    exact (test.append (ih x (u x) e)).weaken (Nat.zero_add k).le

end Plan

end
end FastLDMI.CallTree
