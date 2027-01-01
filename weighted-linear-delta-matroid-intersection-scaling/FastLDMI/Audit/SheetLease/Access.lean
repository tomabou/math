import FastLDMI.Audit.SheetLease.Run

/-! # All saved handles refer to the right version -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.SheetLease
open Arbor Unroll Shear Mutation Steps
noncomputable section

set_option maxHeartbeats 46000
variable {V W K : Type} [DecidableEq V] [Field K]

open PrivateBatch

def Clean (A : Matrix V W K) (q : Line V W K (Packet V W K)) :=
  ∀ H : Shelf V W K, H.Shows A →
    ∃ Q, Safe H q.calls Q ∧ Q.Shows q.val.1

theorem retained (v : Axis V) (C : Finset V) (l : List V) (h : V) (f : V → K)
    (record : (V → K) → List (Term V W K) → Pulse (List (Term V W K)))
    (p : Packet V W K) :
    (finish v C l h f record p).calls = [] ∧
    (finish v C l h f record p).val.1 = p.1 := ⟨rfl,rfl⟩

omit [Field K] in
theorem before {A : Matrix V W K} {B : Type} (p : Pulse B)
    (f : B → Line V W K (Packet V W K)) (h : Clean A (f p.val)) :
    Clean A (paid p >>= f) := h

omit [Field K] in
theorem after {A : Matrix V W K} (p : Line V W K (Packet V W K))
    (f : Packet V W K → Line V W K (Packet V W K))
    (e : ∀ z, (f z).calls = [] ∧ (f z).val.1 = z.1)
    (h : Clean A p) : Clean A (p >>= f) := by
  simp only [Clean,next_calls,next_val,(e p.val).1,(e p.val).2,List.append_nil]
  exact h

omit [Field K] in
theorem refreeze {A : Matrix V W K} {B : Type} (p : Line V W K B)
    (f : B → Line V W K (Packet V W K))
    (e : ∀ H : Shelf V W K, H.Shows A →
      ∃ Q, Safe H p.calls Q ∧ Clean A (f p.val) ∧ Q.Shows A) :
    Clean A (p >>= f) := by
  intro H s
  obtain ⟨Q,u,r,b⟩ := e H s
  obtain ⟨R,t,k⟩ := r Q b
  exact ⟨R,u.link t,k⟩

omit [Field K] in
theorem clean_choice {A : Matrix V W K} {b : Bool}
    {l r : Unit → Line V W K (Packet V W K)}
    (x : Clean A (l ())) (y : Clean A (r ())) :
    Clean A (choose b l r) := by
  cases b
  · exact y
  · exact x

variable [DecidableEq K]

theorem safe_transfer (v : Axis V) (w : Axis W) (C : Finset V) (l : List V) (h : V)
    (f : V → K) {go : Recur V W K} (e : ∀ A, Clean A (go A)) (carry : Bool)
    (A : Matrix V W K) :
    Clean A (transfer v w C l h f go carry A) := by
  unfold transfer
  apply clean_choice
  · apply refreeze
    intro H s
    refine ⟨H,.hold (s h) (.nil _),?_,s⟩
    apply before
    apply after _ _ (retained _ _ _ _ _ _)
    exact e _
  · intro H s
    have a := (sparse_correct w l h f A).2.2 H s
    have b := after (go (modify w l h f A).val) (finish v C l h f Rows.skip)
      (retained _ _ _ _ _ _) (e _)
    obtain ⟨Q,y,u⟩ := b _ a
    have x : Safe H (modify w l h f A).calls (H.follow (sparse w l h f A).writes) :=
      .hold (s h) (.writes _ _)
    exact ⟨Q,x.link y,u⟩

theorem clean (v : Axis V) (w : Axis W) (C D : Finset V) (l : List V)
    (s : List (Unroll.Event V K)) (k t : ℕ) (b : Bool)
    (r : List (Unroll.Event V K)) (A : Matrix V W K) :
    Clean A (run v w C D l s k t b r A) := by
  induction r generalizing A with
  | nil =>
    rw [run]
    exact fun H u => ⟨H,.nil _,u⟩
  | cons o r ih =>
    rw [run]
    apply before
    apply before
    apply before
    apply clean_choice
    · exact ih A
    · apply before
      apply before
      exact safe_transfer _ _ _ _ _ _ ih _ _

/-- With repeated hub indices allowed, every reference that was taken
earlier is still backed by the same immutable row after all calls. -/
theorem ownership (v : Axis V) (w : Axis W) (C D : Finset V) (l : List V)
    (s : List (Unroll.Event V K)) (k t : ℕ) (b : Bool)
    (r : List (Unroll.Event V K)) (A : Matrix V W K) :
    let q := run v w C D l s k t b r A
    let p := Shear.run v w C D l s k t b r A
    q.val = p.val ∧ Subcalls.elapsed q.tape = p.time ∧
    ∃ Q, Safe (History.begin A) q.calls Q ∧ Q.Shows p.val.1 ∧
      ∀ i g a c, q.calls = a ++ .retain i g :: c →
        ∃ P, Safe (History.begin A) a P ∧ P.row (P.head i) = some g ∧
          Q.row (P.head i) = some g := by
  obtain ⟨value,cost⟩ := original v w C D l s k t b r A
  obtain ⟨Q,u,d⟩ := clean v w C D l s k t b r A _ (History.begins _)
  refine ⟨value,cost,Q,u,by rw [← value];exact d,?_⟩
  intro i g a c e
  rw [e] at u
  exact u.pinned


end
end FastLDMI.Audit.SheetLease
