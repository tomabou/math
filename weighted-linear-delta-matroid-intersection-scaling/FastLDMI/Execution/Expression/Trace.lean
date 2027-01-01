import FastLDMI.Execution.Expression.TableTrace

/-! A successful structural check implies that no field division and no field-zero test occurs in the event list. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type} [Field K] {m n k : ℕ} {f : A → B}

theorem runEntry_ring (p : Expr K f) (h : ringExpr p = true) (x : A) :
    RingTrace (runEntry p x) := by
  induction p with
  | atom a => rw [runEntry]; exact entryOp_ring a h x
  | pair _ _ a b =>
    simp only [ringExpr,Bool.and_eq_true] at h
    have u := a h.1 x
    have v := b h.2 x
    unfold RingTrace at u v ⊢
    simp only [runEntry,paired,List.all_append,u,v]
    rfl
  | seq p _ a b =>
    simp only [ringExpr,Bool.and_eq_true] at h
    have u := a h.1 x
    have v := b h.2 (runEntry p x).value
    unfold RingTrace at u v ⊢
    simp only [runEntry,compose,List.all_append,u,v]
    rfl
  | save p _ a b =>
    simp only [ringExpr,Bool.and_eq_true] at h
    have u := a h.1 x
    have v := b h.2 (x,(runEntry p x).value)
    unfold RingTrace at u v ⊢
    simp only [runEntry,keep,List.all_append,u,v]
    rfl
  | same _ k _ _ a b =>
    simp only [ringExpr,Bool.and_eq_true] at h
    rw [runEntry]
    exact entrySame_ring k (a h.1 x) (b h.2 x)
  | unpack => rw [runEntry]; exact entryUnpack_ring x
  | branch p _ _ a b c =>
    simp only [ringExpr,Bool.and_eq_true] at h
    have u := a h.1.1 x
    have v := b h.1.2 x
    have w := c h.2 x
    unfold RingTrace at u v w ⊢
    cases e : (runEntry p x).value <;>
      simp [runEntry,Evaluation.cond,e,u,v,w,ringEvent]
  | either _ _ _ a b c =>
    simp only [ringExpr,Bool.and_eq_true] at h
    rw [runEntry]
    exact entryEither_ring (a h.1.1 x) (fun i => b h.1.2 (x,i)) (fun i => c h.2 (x,i))
  | table k _ a => rw [runEntry]; exact entryTable_ring k (fun i => a h (x,i))
  | sum _ a => rw [runEntry]; exact entrySum_ring (fun i => a h (x,i))
  | mask _ a => rw [runEntry]; exact entryMask_ring (fun i => a h (x,i))
  | tree _ _ _ _ _ _ _ _ a b c d e f g j =>
    simp only [ringExpr,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨u,v⟩,w⟩,r⟩,s⟩,t⟩,y⟩,z⟩ := h
    unfold RingTrace at *
    simp only [runEntry,entryTree,List.all_append,a u x,b v x,c w x,d r x,e s x,f t x,
      g y x,j z x]
    rfl
  | initial _ _ _ _ a b c d =>
    simp only [ringExpr,Bool.and_eq_true] at h
    obtain ⟨⟨⟨u,v⟩,w⟩,r⟩ := h
    unfold RingTrace at *
    simp only [runEntry,entryInitial,List.all_append,a u x,b v x,c w x,d r x]
    rfl
  | correct _ _ a => rw [runEntry]; exact a h x

end FastLDMI.Steps
