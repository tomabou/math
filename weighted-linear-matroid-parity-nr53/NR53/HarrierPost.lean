import NR53.SilentPostCommit
import NR53.SilentEditPull

/-! Maintain a sparse list covering every materialized directory entry without inspecting the whole array. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Reserve Reserve.Splice OrderTree
variable {F : Type} [Field F] [DecidableEq F] {p p' p'' : Tablet F}
  {a : Front.Data F} {q : Reserve.Index} {j t k i l r : ℕ}

def HeadersListed (p : Tablet F) : Prop :=
  ∀ j, (p.2.2.1.2 j).2.1 ≠ 0 → Reserve.occurs p.2.2.2 j

structure Notes (p p' : Tablet F) (t : ℕ) : Prop where
  valid : HeadersListed p → HeadersListed p'
  length : p'.2.2.2.1 ≤ p.2.2.2.1 + t

theorem Notes.refl (p : Tablet F) : Notes p p 0 := ⟨id,le_rfl⟩

theorem Notes.step (d : p'.2.2 = p.2.2) : Notes p p' t := by
  constructor
  · unfold HeadersListed
    rw [d]
    exact id
  rw [d]
  exact Nat.le_add_right ..

theorem Notes.trans (a : Notes p p' t) (b : Notes p' p'' r) : Notes p p'' (t+r) :=
  ⟨b.valid ∘ a.valid,(b.length.trans (Nat.add_le_add_right a.length _)).trans_eq
    (Nat.add_assoc ..)⟩

theorem Notes.mono (a : Notes p p' t) (e : t ≤ r) : Notes p p' r :=
  ⟨a.valid,a.length.trans (Nat.add_le_add_left e _)⟩

theorem Notes.single (d : p'.2.2.2 = pushId i p.2.2.2)
    (u : ∀ k, k ≠ i → p'.2.2.1.2 k = p.2.2.1.2 k) : Notes p p' 1 := by
  refine ⟨?_,by rw [d]; exact le_rfl⟩
  intro h k e
  rw [d,Reserve.occurs_push]
  by_cases a : k = i
  · exact .inr a.symm
  rw [u k a] at e
  exact .inl (h k e)

/-! The same index used for an explicit wake or an upward contraction is appended to the list. -/
theorem wake_notes (a : Front.Data F) (p : Tablet F) (i t : ℕ) :
    Notes p (awakenAt a p i t) 1 :=
  Notes.single (i:=a.2.1 i) rfl (fun _ e => store_other _ _ e)

theorem raise_notes (a : Front.Data F) (p : Tablet F) (k i : ℕ) :
    Notes p (raisePart a p k i) 1 :=
  Notes.single (i:=Reserve.keyAt a p.2.2.1 k (Reserve.boss (asOffice a p) k i - 1))
    rfl (fun _ e => store_other _ _ e)

theorem Stairs.notes (h : Stairs a q k i p t p') : Notes p p' t := by
  induction h with
  | stop => exact Notes.refl _
  | more _ _ _ g =>
    rw [Nat.add_comm]
    exact (raise_notes ..).trans g

/-! For a publication, no other raw header changes even when the promotion test fails. -/
theorem post_notes (a : Front.Data F) (p : Tablet F) (q : Reserve.Index) (k i : ℕ) (b : Bool) :
    Notes p (postAt a p q k i b) 1 := by
  refine Notes.single (i:=noteAt a p q k i) rfl ?_
  intro j e
  change (consolidate a p.1 p.2.1 p.2.2.1 k (Reserve.corrected (asOffice a p) k i)
    (contactsAt a p q k i)).2 j = _
  unfold consolidate
  dsimp only
  split
  · exact store_other _ _ e
  rfl

end NR53.Front.Look
