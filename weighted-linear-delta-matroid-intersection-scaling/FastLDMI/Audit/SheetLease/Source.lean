import FastLDMI.Audit.SheetLease.Touch

/-!
# Provenance and lifetime of a row reference

For the row read at a particular position in the access log, recover the
last directory write, or prove it was never overwritten. Every intervening
prefix of the continuation keeps the captured reference valid.
-/

namespace FastLDMI.Audit.SheetLease
noncomputable section
set_option maxHeartbeats 65000

variable {V W K : Type} [DecidableEq V]

def Quiet (i : V) (l : List (Touch V W K)) :=
  ∀ g, Touch.publish (i,g) ∉ l

def serial (l : List (Touch V W K)) : ℕ :=
  (l.map fun t => match t with | .retain .. => 0 | .publish _ => 1).sum

namespace Safe

variable {H P Q : Shelf V W K} {l r : List (Touch V W K)}

theorem serial_eq (s : Safe H l Q) : Q.next = H.next + serial l := by
  induction s with
  | nil => rfl
  | hold _ _ ih => simpa [serial] using ih
  | store _ ih =>
    simp only [serial,List.map_cons,List.sum_cons,History.install] at ih ⊢
    omega

theorem cut (s : Safe H (l ++ r) Q) : ∃ P, Safe H l P ∧ Safe P r Q := by
  induction l generalizing H with
  | nil => exact ⟨H,.nil H,s⟩
  | cons x l ih =>
    cases s with
    | hold e d =>
      obtain ⟨P,u,v⟩ := ih d
      exact ⟨P,.hold e u,v⟩
    | store d =>
      obtain ⟨P,u,v⟩ := ih d
      exact ⟨P,.store u,v⟩

/-- Either the old pointer is intact, or the *last* update at this key
installed a previously unavailable row. This statement is about row
identities and remains informative when several rows are equal. -/
theorem latest (s : Safe H l Q) (i : V) :
    (Quiet i l ∧ Q.head i = H.head i) ∨
      ∃ a b R g, l = a ++ .publish (i,g) :: b ∧ Quiet i b ∧
        Safe H a R ∧ Safe (R.install i g) b Q ∧ Q.head i = .inr R.next := by
  induction s with
  | nil => exact .inl ⟨fun _ => by simp,rfl⟩
  | hold e _ ih =>
    rcases ih with ⟨q,m⟩ | ⟨a,b,R,g,d,q,h,k,m⟩
    · exact .inl ⟨fun v => by simp [q v],m⟩
    · exact .inr ⟨_::a,b,R,g,congrArg (List.cons _) d,q,.hold e h,k,m⟩
  | @store H p l Q t ih =>
    obtain ⟨j,v⟩ := p
    rcases ih with ⟨q,m⟩ | ⟨a,b,R,g,d,q,h,k,m⟩
    · by_cases a : j = i
      · subst j
        exact .inr ⟨[],l,H,v,rfl,q,.nil H,t,m.trans (Function.update_self ..)⟩
      · refine .inl ⟨?_,m.trans (Function.update_of_ne (Ne.symm a) ..)⟩
        intro g d
        rcases List.mem_cons.mp d with b|b
        · exact a (Prod.mk.inj (Touch.publish.inj b)).1.symm
        · exact q g b
    · exact .inr ⟨_::a,b,R,g,congrArg (List.cons _) d,q,.store h,k,m⟩

end Safe

def Origin (A : Matrix V W K) (i : V) (g : W → K)
    (l : List (Touch V W K)) (P : Shelf V W K) :=
  (Quiet i l ∧ P.head i = .inl i ∧ A i = g) ∨
    ∃ a b R, l = a ++ .publish (i,g) :: b ∧ Quiet i b ∧
      Safe (History.begin A) a R ∧ Safe (R.install i g) b P ∧
      P.head i = .inr (serial a) ∧ R.row (.inr (serial a)) = none

/-- All prefixes of the remainder can use precisely this captured pointer. -/
def Holds (i : V) (g : W → K) (r : List (Touch V W K)) (P Q : Shelf V W K) :=
  ∀ a b, r = a ++ b → ∃ R, Safe P a R ∧ Safe R b Q ∧ R.row (P.head i) = some g

variable {A : Matrix V W K} {i : V} {g : W → K} {P Q : Shelf V W K}
    {l r : List (Touch V W K)}

theorem origin (s : Safe (History.begin A) l P)
    (e : P.row (P.head i) = some g) : Origin A i g l P := by
  rcases s.latest i with ⟨q,m⟩ | ⟨a,b,R,v,d,q,u,w,m⟩
  · exact .inl ⟨q,m,Option.some.inj ((s.stable (History.begins A i)).symm.trans (m ▸ e))⟩
  · rw [m] at e
    have val : v = g := Option.some.inj ((w.stable (R.fresh_slot i v).2).symm.trans e)
    subst v
    have t : R.next = serial a := by simpa only [History.begin,Nat.zero_add] using u.serial_eq
    exact .inr ⟨a,b,R,d,q,u,w,m.trans (congrArg Sum.inr t),by rw [← t];exact (R.fresh_slot i g).1⟩

theorem lineage (s : Safe (History.begin A) (l ++ .retain i g :: r) Q) :
    ∃ P, Safe (History.begin A) l P ∧ P.row (P.head i) = some g ∧
      Origin A i g l P ∧ Holds i g r P Q := by
  obtain ⟨P,left,right⟩ := s.cut
  cases right with
  | hold e t =>
    refine ⟨P,left,e,origin left e,?_⟩
    intro a b d
    rw [d] at t
    obtain ⟨R,u,v⟩ := t.cut
    exact ⟨R,u,v,u.stable e⟩

end
end FastLDMI.Audit.SheetLease
