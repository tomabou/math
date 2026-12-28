import GMP.Near.Tiny.Joined

/-!
# A scalar request and its semantic predicate

The request is fixed for the whole sequence of retries. Its
table mask need only describe the numerical decision. Activity
and the exact global exclusion are inspected separately.
-/

namespace GMP.Near.Tiny

abbrev Filter := ℕ × ℕ × ℕ × ℕ
def message (f : Filter) (s x : ℕ) : Packet :=
  (s,f.1,f.2.1,f.2.2.1,f.2.2.2,x)

namespace Site

structure Tests (a : Site) (f : Filter) (P : ℕ → Prop) : Prop where
  cuts : f.1 < bounds a.d
  matrix : f.2.1 < tests a.d
  left : f.2.2.1 < bitmap a.d
  right : f.2.2.2 < bitmap a.d
  test : ∀ s, Positions a.d a.lib a.owner s → ∀ x, ∀ i < a.length,
    bit (a.d,message f s x,i) = 1 ↔ P (a.row i)

def zone (a : Site) (r : ℕ) := ∃ i < a.length, a.row i = r

variable {E : Type}

def wanted (a : Site) (P : ℕ → Prop) (S : Bins.Snapshot E) (ref r : ℕ) :=
  a.zone r ∧ Aggregate.eligible S ref P r

structure State (a : Site) (S : Bins.Snapshot E) (ref s x : ℕ) : Prop where
  maintained : a.Local S s
  exclusion : a.Block S ref s x
  bound : x < radix a.d

variable {S : Bins.Snapshot E} {a : Site} {s x i ref : ℕ} {f : Filter}
    {P : ℕ → Prop} {r : Reply}

theorem Local.initial (h : a.Local S s) (ref : ℕ) : a.State S ref s 0 :=
  ⟨h,Or.inl rfl,Tiny.pos _⟩

theorem State.fit (h : a.State S ref s x) (t : a.Tests f P) :
    Fits a.d (message f s x) :=
  ⟨h.maintained.pos.width,t.cuts,t.matrix,t.left,t.right,h.bound⟩

theorem State.miss (h : a.State S ref s x) (t : a.Tests f P)
    (no : ∀ i < a.d.1, accepts (a.d,message f s x,i) ≠ true) :
    Union.Result (a.wanted P S ref) 0 := by
  rw [Union.Result,ite_eq_left rfl]
  rintro _ ⟨⟨i,hi,rfl⟩,yes,ok⟩
  exact no i (hi.trans_le h.maintained.width) ((accepts_iff _).mpr
    ⟨h.maintained.live i hi ok.1,h.exclusion.permits h.maintained hi ok,
      (t.test _ h.maintained.pos _ i hi).mpr yes⟩)

theorem State.hit (h : a.State S ref s x) (t : a.Tests f P)
    (pick : Candidate a.d (message f s x) r i) :
    i < a.length ∧ 0 < a.shade s i ∧ a.shade s i ≠ x ∧ P (a.row i) := by
  obtain ⟨positive,ne,yes⟩ := (accepts_iff _).mp pick.eligible
  have hi := h.maintained.inside pick.bounded positive
  exact ⟨hi,positive,ne,(t.test _ h.maintained.pos x _ hi).mp yes⟩

theorem State.accept (h : a.State S ref s x) (t : a.Tests f P)
    (pick : Candidate a.d (message f s x) r i) (ok : Aggregate.available S ref (a.row i)) :
    Union.Result (a.wanted P S ref) (a.row i+1) := by
  rw [Union.Result,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
  have h' := h.hit t pick
  exact ⟨⟨i,h'.1,rfl⟩,h'.2.2.2,ok⟩

end Site
end GMP.Near.Tiny
