import FastLDMI.Blocking.Truth

/-!
Contacts of a local table. Between distinct pockets this is one
physical bilinear contact followed by a grade comparison. Between
two vectors belonging to one pocket it is identically zero. No
lowest-common-ancestor search is part of the scalar implementation.
-/

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
variable {u : Family T I R K}


def gates (F : Frozen T I R K) (d : ℕ) (P : Finset (Finset (V T I R)))
    (H : Finset (V T I R)) : Gates Unit (V T I R) where
  keep _ x y := F.level d x + F.level d y = 2 * F.atCut d H ∧
    ∀ C ∈ P, ¬(x ∈ C ∧ y ∈ C)
  symm _ x y := by simp only [add_comm,and_comm]

def table (F : Frozen T I R K) (d : ℕ) (P : Finset (Finset (V T I R)))
    (H : Finset (V T I R)) : Mat (V T I R) K := (gates F d P H).restrict F.A ()

theorem Focus.alt (f : Focus M F d P H) : Alt (table F d P H) :=
  (gates F d P H).alt f.valid.same.alt _

theorem Focus.separate (f : Focus M F d P H)
    (a : Awake P x) (b : Awake P y) (ne : x ≠ y)
    (m : i ∈ pocket P x) (n : j ∈ pocket P y) :
    ∀ C ∈ P, ¬(i ∈ C ∧ j ∈ C) := by
  rintro C h ⟨p,r⟩
  exact ne (f.unique a b m (f.cover h r n p))

theorem Focus.entry (f : Focus M F d P H)
    (a : Awake P x) (b : Awake P y) (ne : x ≠ y)
    (m : i ∈ pocket P x) (n : j ∈ pocket P y) :
    table F d P H i j =
      if F.level d i + F.level d j = 2 * F.atCut d H then F.A i j else 0 := by
  by_cases e : F.level d i + F.level d j = 2 * F.atCut d H
  · rw [if_pos e]
    exact if_pos ⟨e,f.separate a b ne m n⟩
  rw [if_neg e]
  exact if_neg (fun r => e r.1)

theorem Focus.coupling (f : Focus M F d P H) (k : x ∈ H) (l : y ∈ H)
    (a : Awake P x) (b : Awake P y) (ne : x ≠ y)
    (m : i ∈ pocket P x) (n : j ∈ pocket P y) :
    table F d P H i j = tightTable F d i j := by
  rw [f.entry a b ne m n]
  simp only [tightTable,tightGate,Gates.restrict,gradeContact,f.joint k l a b ne m n]

theorem Focus.within (f : Focus M F d P H)
    (m : i ∈ pocket P x) (n : j ∈ pocket P x) : table F d P H i j = 0 := by
  by_cases a : ClearAt P x
  · rw [a.pocket_eq,mem_singleton] at m n
    rw [m,n,f.alt.diag]
  exact if_neg (fun e => e.2 _ (f.maximal a) ⟨m,n⟩)

theorem Focus.zero_contact (f : Focus M F d P H) {v w : V T I R → K}
    (m : Supp (pocket P x) v) (n : Supp (pocket P x) w) :
    contact (table F d P H) v w = 0 := by
  by_contra z
  obtain ⟨i,j,k,l,e⟩ := witness z
  exact e (f.within (by_contra fun a => k (m _ a)) (by_contra fun b => l (n _ b)))

theorem Focus.product (f : Focus M F d P H) {v w : V T I R → K} {p q : ℤ}
    (a : Awake P x) (b : Awake P y) (ne : x ≠ y)
    (m : ∀ i, v i ≠ 0 → i ∈ pocket P x ∧ F.level d i = p)
    (n : ∀ j, w j ≠ 0 → j ∈ pocket P y ∧ F.level d j = q) :
    contact (table F d P H) v w =
      if p+q = 2*F.atCut d H then contact F.A v w else 0 := by
  split
  · rename_i h
    apply contact_eq
    intro i j k l
    rw [f.entry a b ne (m _ k).1 (n _ l).1,(m _ k).2,(n _ l).2,if_pos h]
  rename_i h
  by_contra z
  obtain ⟨i,j,k,l,e⟩ := witness z
  apply e
  rw [f.entry a b ne (m _ k).1 (n _ l).1,(m _ k).2,(n _ l).2,if_neg h]

theorem Rows.agree (r : Rows M F d P u) (f : Focus M F d P H)
    (m : x ∈ ground F P H t s) (n : y ∈ ground F P H t s) :
    pull (table F d P H) (u s) x y = pull (tightTable F d) (u s) x y := by
  by_cases e : x = y
  · subst y
    rw [(pull_alt f.alt _).diag,(pull_alt (tight_alt r.valid) _).diag]
  obtain ⟨_,a,h⟩ := floor_mem.mp (f.ground_sub m)
  obtain ⟨_,b,k⟩ := floor_mem.mp (f.ground_sub n)
  exact contact_eq fun _ _ l p =>
    f.coupling h k a b e (r.supports a _ _ l) (r.supports b _ _ p)

theorem Rows.local_iff (r : Rows M F d P u) (f : Focus M F d P H) (z : Option (V T I R → K)) :
    Dressed (table F d P H) (u s) (ground F P H t s) z ↔
    Dressed (tightTable F d) (u s) (ground F P H t s) z :=
  observes_congr (pull_alt f.alt _) (pull_alt (tight_alt r.valid) _)
    (fun _ m _ n => r.agree f m n) (fun _ _ => rfl)

theorem Rows.local_shell (r : Rows M F d P u) (f : Focus M F d P H) (z : V T I R → K) :
    Dressed (table F d P H) (u s) (ground F P H ∅ s) (some z) ↔
      test z (answer F d P u H s) ≠ 0 :=
  (r.local_iff f _).trans (r.shell_iff f z).symm

theorem Truth.local_root (r : Truth M F d P u) (f : Focus M F d P univ) :
    Dressed (table F d P univ) (u s) (ground F P univ t s) none ↔
      t.card*d = 2*s.card ∧ Reg M (axes t s) :=
  (r.local_iff f _).trans (r.root f)

end
end FastLDMI.Blocking.Regions
