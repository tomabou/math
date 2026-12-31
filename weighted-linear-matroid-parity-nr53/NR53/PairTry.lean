import NR53.Peek

/-! Scan for two pivots and change the masks and pending log only
if both pivots are present. A rejected pair stays dependent under
any subsequent independent extension of the chosen pairs. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Greedy
open Finset Matrix Module
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
variable {E : Coefs F r} {i : Fin p} {l k : Fin r}
variable [DecidableEq F] {x : Input F} {u v : Answer}
variable {c : Cache F} {s : Mem Bool} {w : Mem F}
abbrev Local (F : Type) := Answer × Cache F
abbrev Step (F : Type) := Bool × Pin F × Pin F

def trial (r : ℕ) (s : Mem Bool) (c : Cache F) (i : ℕ) : Step F :=
  let a := peek r s c (2*i)
  let b := peek r (store s a.2.1 false) (push c a.2) (2*i+1)
  (a.1 && b.1,a.2,b.2)

def mark (u : Answer) (i l k : ℕ) : Answer :=
  (store u.1 i true,store (store u.2 l false) k false)

def accept (i : ℕ) (z : Local F) (d : Step F) : Local F :=
  if d.1 then
    (mark z.1 i d.2.1.1 d.2.2.1,push (push z.2 d.2.1) d.2.2)
  else z

def test (r : ℕ) (z : Local F) (i : ℕ) :=
  accept i z (trial r z.1.2 z.2 i)

def TrueAt (x : Input F) (z : Local F) :=
  ∃ E, Live x.matrix (pairsAt x z.1) (unitsAt x z.1) E ∧
    Cached z.2 x.matrix (unitsAt x z.1) E

omit [Field F] [DecidableEq F] in
theorem mask (x : Input F) (u : Answer) : Marks u.2 (unitsAt x u) :=
  fun _ => by simp [unitsAt,singles]

theorem marks_eq {s : Mem Bool} {U V : Selection r} (a : Marks s U) (b : Marks s V) :
    U = V := by ext l;exact (a l).symm.trans (b l)

omit [Field F] [DecidableEq F] in
theorem mark_pair (x : Input F) (u : Answer) (i : Fin x.pairs) (l k : ℕ) :
    pairsAt x (mark u i.val l k) = insert i (pairsAt x u) := by
  ext j
  unfold pairsAt Input.decode
  simp only [mem_filter,mem_univ,true_and,mem_insert]
  change store u.1 i.val true j.val = true ↔ _
  by_cases e : j = i
  · subst j;simp
  · rw [store_other _ _ (mt Fin.ext e),or_iff_right e]

omit [Field F] [DecidableEq F] in
theorem mark_unit (x : Input F) (u : Answer) (i : ℕ) (l k : Fin x.rows) :
    unitsAt x (mark u i l.val k.val) = ((unitsAt x u).erase l).erase k :=
  marks_eq (mask x _) (((mask x u).erase l).erase k)

def Blocked (A : Mat F r p) (J : Selection p) (i : Fin p) :=
  i ∈ J ∨ ¬Free A (insert i J)

omit [DecidableEq F] in
theorem Blocked.inherited {i : Fin p} (t : Blocked A J i) (s : J ⊆ K) :
    Blocked A K i :=
  t.imp (fun h => s h) (fun z w => z (w.subset (insert_subset_insert i s)))

theorem outcome {E : Coefs F r} (h : Live A J S E) (w : Cached c A S E)
    (q : Marks s S) (i : Fin p) :
    let d := trial r s c i.val
    (d.1 = false ∧ Blocked A J i) ∨
    (d.1 = true ∧ ∃ l k : Fin r, d.2.1.1 = l.val ∧ d.2.2.1 = k.val ∧ Pivots E A i S l k ∧
      Cached (push (push c d.2.1) d.2.2) A ((S.erase l).erase k) (second E A i l k)) := by
  let a := peek r s c (2*i.val+leg false)
  by_cases ha : a.1 = true
  · obtain ⟨l,f,y⟩ := located _ _ _ _ _ ha
    obtain ⟨m,u,t⟩ := hit w q _ _ y
    let b := peek r (store s l.val false) (push c (l.val,f)) (2*i.val+leg true)
    by_cases hb : b.1 = true
    · obtain ⟨k,g,z⟩ := located _ _ _ _ _ hb
      obtain ⟨n,v,j⟩ := hit t (q.erase l) _ _ z
      right
      change peek r s c (2*i.val) = _ at y
      change peek _ _ _ (2*i.val+1) = _ at z
      simp only [trial,y,z,Bool.and_self]
      exact ⟨trivial,l,k,rfl,rfl,⟨m,n,u,v⟩,j⟩
    · left
      change peek r s c (2*i.val) = _ at y
      refine ⟨?_,or_iff_not_imp_left.mpr (fun o => fail_second h o u
        (miss t (q.erase l) _ _ hb))⟩
      simp only [trial,y]
      exact Bool.and_eq_false_iff.mpr (Or.inr (Bool.eq_false_iff.mpr hb))
  · left
    refine ⟨?_,or_iff_not_imp_left.mpr (fun o => fail_first h o (miss w q _ _ ha))⟩
    exact Bool.and_eq_false_iff.mpr (Or.inl (Bool.eq_false_iff.mpr ha))

end NR53.Ordinary.Greedy
