import GMP.Queries.Digit.Build

/-!
# Complete checked reduction with arbitrary legal updates

The allocation and every edit operate on scalar arrays. The output
of an edit is the collection of tables itself. Output relations specify
which records occupy the individual slots of those tables.
-/

namespace GMP.Queries.Digit.Dynamic

open GMP.Cost GMP.Structures GMP.Structures.Mutations GMP.Structures.GroupBy

variable {A R : Type} {M F j N d : ℕ} {f : A → List R} {w : store d A}
  {s t : Multiset (Row A)} {cmd : Command (Row A)}

theorem create_own (b : A) :
    Own M F j N (create b ((M,F,F^j),N)).1 [] := by
  exact ⟨rfl,⟨Array.size_replicate,by simp⟩,Rings.start_stored _ _ _ _⟩

theorem create_cost (M N F t : ℕ) (b : A) :
    (create b ((M,F,t),N)).2 = 12+14*M+11*(N*F) := by
  simp only [create,Cost.bind,Cost.mul,Cost.add,Rings.start_cost,block,alloc,ret]
  omega

theorem setup_spec (b : A) (d : ℕ) :
    Stored M F N d j (setup d b ((M,F,F^j),N)).1 0 := by
  induction d generalizing A j with
  | zero => exact initial_index M b
  | succ d ih =>
    simp only [Stored,setup,build,Cost.bind_val,Cost.mul,frame,← pow_succ]
    have ht : tips F j N ([] : List (Row A)) = 0 := by
      simpa [tips,gather,part,heads] using all_empty (T := Row A) (N*F)
    have hv : next F j N ([] : List (Row A)) = 0 := by
      simpa [next,gather,part] using all_empty (T := Row (A × A)) (N*F)
    refine ⟨[],rfl,create_own b,?_,?_⟩
    · rw [ht]; exact initial_index M b
    · rw [hv]; exact ih (j := j+1) (b,b)

theorem setup_cost (M N F t d : ℕ) (b : A) :
    (setup d b ((M,F,t),N)).2 = 1+3*M + d*(17+17*M+11*(N*F)) := by
  induction d generalizing A t with
  | zero => simp [setup,initial,alloc]
  | succ d ih =>
    simp only [setup,build,Cost.bind_cost,frame,create_cost,initial,alloc,Cost.mul,ih,Nat.succ_mul]
    omega

/-- The two outputs are the multiset of representative occurrences
and the multiset of closed walks. Order in a physical array is by slot. -/
inductive Readout (M : ℕ) : {A : Type} → (d : ℕ) → (A → List R) →
    store d A → Multiset R → Multiset (Walk R) → Prop
  | last {A : Type} {f : A → List R} {u : Registry A} {s : Multiset (Row A)}
      (h : Index M u s) : Readout M 0 f u 0 (s.map (render f))
  | level {A : Type} {f : A → List R} {d : ℕ} {w : store (d+1) A}
      {s : Multiset (Row A)} {P : Multiset R} {W : Multiset (Walk R)}
      (h : Index M w.2.1 s) (k : Readout M d (both f) w.2.2 P W) :
      Readout M (d+1) f w (expand f s + P) W

theorem stored_outputs (h : Stored M F N d j w s) (f : A → List R) :
    ∃ P W, Readout M d f w P W ∧ Shape F N j d f s P W := by
  induction d generalizing j A with
  | zero => exact ⟨_,_,.last h,.last _ _ _⟩
  | succ d ih =>
    rw [Stored] at h
    obtain ⟨xs,rfl,_,head,tail⟩ := h
    obtain ⟨P,W,a,b⟩ := ih tail (both f)
    exact ⟨_,W,.level head a,.level xs b⟩

theorem empty_legal (M F j N : ℕ) (f : A → List R) : Legal M F j N f 0 :=
  ⟨by simp,by simp⟩

theorem changed (pos : 0 < F) (valid : Stored M F N d j w s)
    (hs : Legal M F j N f s) (ht : Legal M F j N f t) (e : Toggle cmd s t) :
    let z := step d (w,cmd)
    Stored M F N d j z.1 t ∧ z.2 ≤ charge d :=
  (step_spec pos f).change valid hs ht e

theorem answer {w : store d A}
    (pos : 0 < F) (cover : N ≤ F^d)
    (valid : Stored M F N d 0 w s) (ok : Legal M F 0 N original s) :
    ∃ P W, Readout M d original w P W ∧ ∀ (p : ℕ → Bit) (r g : A → Bit),
      (∀ x ∈ s, r x.2.2.2 = g x.2.2.2 + p x.2.1 + p x.2.2.1) →
        Query F N d (expand original s) P W r g := by
  obtain ⟨P,W,a,b⟩ := stored_outputs valid original
  exact ⟨P,W,a,fun _ _ _ h => b.query pos ok cover h⟩

end GMP.Queries.Digit.Dynamic
