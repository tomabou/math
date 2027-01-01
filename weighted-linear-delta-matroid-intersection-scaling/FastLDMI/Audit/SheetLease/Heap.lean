import FastLDMI.Audit.Mutation.Shear

/-!
# Ghost identities of immutable rows

Any number of initial rows may have equal values. The indices on the left
are names of their initial references. A freshly allocated row receives
a right index. The log below belongs only to the proof and is not a
run-time array maintained by the algorithm.
-/

namespace FastLDMI.Audit.SheetLease
noncomputable section

variable {V R : Type}

structure History (V R : Type) where
  initial : V → R
  head : V → V ⊕ ℕ
  next : ℕ
  fresh : Fin next → R

namespace History
variable (H : History V R)

def begin (a : V → R) : History V R := ⟨a,Sum.inl,0,Fin.elim0⟩

def row : V ⊕ ℕ → Option R
  | .inl i => some (H.initial i)
  | .inr n => if h : n < H.next then some (H.fresh ⟨n,h⟩) else none

def Shows (A : V → R) : Prop := ∀ i, H.row (H.head i) = some (A i)

theorem begins (A : V → R) : (begin A).Shows A := fun _ => rfl

def Preserves (Q : History V R) :=
  ∀ ⦃t r⦄, H.row t = some r → Q.row t = some r

theorem Preserves.trans {H Q S : History V R}
    (h : H.Preserves Q) (k : Q.Preserves S) : H.Preserves S :=
  fun ⦃_ _⦄ e => k (h e)

variable [DecidableEq V]

/-- One allocation and one directory replacement. Immutable data is
retained as a proof of what can be accessed by existing handles. -/
def install (j : V) (r : R) : History V R :=
  ⟨H.initial,Function.update H.head j (.inr H.next),H.next+1,Fin.snoc H.fresh r⟩

theorem preserved (j : V) (r : R) : H.Preserves (H.install j r) := by
  rintro (i|n) s h
  · exact h
  · simp only [row] at h
    split at h
    next e =>
      simp only [row,install,show n < H.next+1 by omega,dif_pos]
      have f := Fin.snoc_castSucc (α:=fun _ => R) r H.fresh (⟨n,e⟩ : Fin H.next)
      exact (congrArg some f).trans h
    cases h

theorem fresh_slot (j : V) (r : R) :
    H.row (.inr H.next) = none ∧
    (H.install j r).row (.inr H.next) = some r := by
  constructor
  · simp [row]
  · simpa only [row,install,dif_pos (Nat.lt_succ_self _)] using
      congrArg some (Fin.snoc_last (α:=fun _ => R) r H.fresh)

theorem advance {A : V → R} (v : H.Shows A) (j : V) (r : R) :
    (H.install j r).Shows (Function.update A j r) := by
  intro i
  by_cases e : i = j
  · subst i
    rw [Function.update_self]
    have x : (H.install j r).head j = .inr H.next := Function.update_self ..
    rw [x]
    exact (H.fresh_slot j r).2
  · rw [Function.update_of_ne e]
    have x : (H.install j r).head i = H.head i := Function.update_of_ne e ..
    rw [x]
    exact H.preserved j r (v i)

def follow (u : List (V × R)) : History V R :=
  u.foldl (fun Q p => Q.install p.1 p.2) H

theorem follow_append (u v : List (V × R)) :
    H.follow (u ++ v) = (H.follow u).follow v := List.foldl_append

theorem stable (u : List (V × R)) : H.Preserves (H.follow u) := by
  induction u generalizing H with
  | nil => exact fun ⦃_ _⦄ e => e
  | cons p u ih => exact (H.preserved p.1 p.2).trans (ih _)

theorem count (u : List (V × R)) : (H.follow u).next = H.next+u.length := by
  induction u generalizing H with
  | nil => rfl
  | cons p u ih =>
    change ((H.install p.1 p.2).follow u).next = _
    rw [ih,List.length_cons]
    change H.next+1+u.length = _
    omega

/-- In particular the reference captured by a recursive caller stays
valid even if the corresponding row was replaced repeatedly. -/
theorem captured {A : V → R} (v : H.Shows A) (i : V) (u : List (V × R)) :
    (H.follow u).row (H.head i) = some (A i) :=
  H.stable u (v i)

end History
end
end FastLDMI.Audit.SheetLease
