import GMP.Time.Search.CutDepth

/-!
# Recovering owners even during the last round

An outer zero-weight cut may contain several positive components.
Ownership is read from the highest positive ancestor of a leaf, with
one exception for the bud itself. Distinct positive components have
distinct outside buds, also in this case.
-/

namespace GMP.Search.Frozen

open GMP.Graphic GMP.Cost GMP.Panels.Ancestry Cuts Names Ordered.Input UMP.HI

variable {n m k i j : ℕ} {x : Node n m} {t : State (Node n m) Bit}
  {c : Config (Node n m)} {f : Family (Node n m)}
  {q : Book} {p : Tags.Table} {b : Memo} {d : Table}

def owner (d : Table) (z : ℕ) (a : Jump) :=
  if (getRow d z).tip = 0 then a.2 else z

def through (d : Table) (z : ℕ) :=
  if (getRow d z).tip = 0 then z else (getRow d z).tip

theorem Recorded.tip (w : Recorded d f c t k) (hi : f.keep k i) :
    (getRow d (f.cid k i)).tip = num (f.row i).tip := by
  unfold Row.tip; rw [w.active i hi]; rfl

theorem Recorded.present (w : Recorded d f c t k) (a : ℕ) (ha : a < 2*Tree.capacity n m) :
    (getRow d a).tip ≠ 0 ↔ ∃ i, f.keep k i ∧ a = f.cid k i := by
  constructor
  · intro nz
    by_contra none
    have no (i) (hi : f.keep k i) (e : a = f.cid k i) := none ⟨i,hi,e⟩
    apply nz
    unfold Row.tip; rw [w.other _ ha no]; rfl
  rintro ⟨i,hi,rfl⟩
  rw [w.tip hi]
  exact (positive _).ne'

theorem Recorded.bud (w : Recorded d f c t k) (x : Node n m) :
    (getRow d (num x)).tip ≠ 0 ↔ ∃ i, f.keep k i ∧ f.outer k i ∧ x = (f.row i).bud := by
  have small := bound x
  rw [w.present _ (by omega)]
  constructor
  · rintro ⟨i,kp,e⟩
    by_cases o : f.outer k i
    · rw [Family.cid,ite_eq_left o] at e
      exact ⟨i,kp,o,Names.injective e⟩
    rw [Family.cid,ite_eq_right o] at e
    omega
  rintro ⟨i,hi,o,rfl⟩
  exact ⟨i,hi,(ite_eq_left o).symm⟩

theorem Recorded.entrance (w : Recorded d f c t k) (hi : f.keep k i) (o : f.outer k i) :
    through d (num (f.row i).bud) = num (f.row i).tip := by
  have eq := w.tip hi
  rw [Family.cid,ite_eq_left o] at eq
  rw [through,eq,ite_eq_right (positive _).ne']

theorem Recorded.exit (w : Recorded d f c t k) (h : Frame f c t k p q)
    (hi : f.keep k i) (a : x ∈ (f.row i).members) : (getRow d (num x)).tip = 0 := by
  by_contra diff
  obtain ⟨j,hj,oj,rfl⟩ := (w.bud x).mp diff
  exact h.date.bud_out hj oj hi a

def Includes (f : Family (Node n m)) (i : ℕ) (x : Node n m) :=
  x ∈ (f.row i).members ∨ x = (f.row i).bud

theorem Recorded.names (w : Recorded d f c t k) (h : Frame f c t k p q)
    (x : Node n m) (i : ℕ) (hi : f.keep k i) (o : f.outer k i)
    (inside : Includes f i x) :
    owner d (num x) (f.cursor k (.raw x)) = num (f.row i).bud := by
  rcases inside with hit|rfl
  · have a : i ∈ f.chain k (.raw x) :=
      Family.mem_chain.mpr ⟨hi,Finset.singleton_subset_iff.mpr hit,by simp⟩
    obtain ⟨j,hj,oj,mem,eq⟩ := h.date.outer_at (show (f.chain k (.raw x)).Nonempty from ⟨i,a⟩)
    rw [owner,ite_eq_left (w.exit h hi hit),eq,h.date.outer_unique hj hi oj o x mem hit]
  exact ite_eq_right ((w.bud _).mpr ⟨i,hi,o,rfl⟩)

theorem Recorded.find (w : Recorded d f c t k) (h : Frame f c t k p q) (x : Node n m)
    (nz : owner d (num x) (f.cursor k (.raw x)) ≠ 0) :
    ∃ i, f.keep k i ∧ f.outer k i ∧ Includes f i x := by
  by_cases e : (getRow d (num x)).tip = 0
  · rw [owner,ite_eq_left e] at nz
    by_cases a : (f.chain k (.raw x)).Nonempty
    · obtain ⟨j,hj,oj,mem,_⟩ := h.date.outer_at a
      exact ⟨j,hj,oj,.inl mem⟩
    rw [Family.cursor_blank (Finset.not_nonempty_iff_eq_empty.mp a)] at nz
    exact (nz rfl).elim
  obtain ⟨i,hi,o,e⟩ := (w.bud x).mp e
  exact ⟨i,hi,o,.inr e⟩

theorem Recorded.owner_iff (w : Recorded d f c t k) (h : Frame f c t k p q)
    (x : Node n m) (i : ℕ) (hi : f.keep k i) (o : f.outer k i) :
    owner d (num x) (f.cursor k (.raw x)) = num (f.row i).bud ↔ Includes f i x := by
  refine ⟨fun same => ?_,w.names h x i hi o⟩
  obtain ⟨j,hj,oj,mem⟩ := w.find h x (same ▸ (positive _).ne')
  have eq : f.cid k j = f.cid k i := by
    rw [Family.cid,Family.cid,ite_eq_left oj,ite_eq_left o]
    exact (w.names h x j hj oj mem).symm.trans same
  exact h.date.cid_inj hj hi eq ▸ mem

end GMP.Search.Frozen
