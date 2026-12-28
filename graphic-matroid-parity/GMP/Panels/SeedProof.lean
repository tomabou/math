import GMP.Panels.Seed

/-!
# A partial registry for a prefix of the global address interval
-/

namespace GMP.Panels.Seed

open GMP.Cost GMP.Shell Colors

variable {n k : ℕ} {a : Array Meta} {u : Front (Fin n)} {s : Store}

structure Prefix (u : Front (Fin n)) (k : ℕ) (s : Store) : Prop where
  size : s.1.size = n
  lists : ∀ c : Fin n, ∃ x xs, s.2[c.val]? = some (x,xs.length) ∧
    Linked s.1 u.keep c x xs ∧ xs.Nodup ∧
    ∀ i, i ∈ xs ↔ i.val < k ∧ u.tint i = c

def empty (n : ℕ) : Store :=
  (Array.replicate n (false,0,0),Array.replicate n (0,0))

theorem Prefix.empty (u : Front (Fin n)) : Prefix u 0 (Seed.empty n) := by
  refine ⟨Array.size_replicate,?_⟩
  intro c
  exact ⟨0,[],by simp [Seed.empty],.nil _,.nil,by simp⟩

theorem Prefix.done (g : Prefix u n s) : Rep u s := by
  intro c
  obtain ⟨x,xs,head,list,distinct,member⟩ := g.lists c
  exact ⟨x,xs,head,list,distinct,by simpa using member⟩

theorem Prefix.add (i : Fin n) (g : Prefix u i.val s) :
    Prefix u (i.val+1) (added s u i) := by
  refine ⟨Array.size_setIfInBounds.trans g.size,?_⟩
  intro c
  obtain ⟨x,xs,head,list,distinct,member⟩ := g.lists c
  have linked : Linked (added s u i).1 u.keep c x xs := by
    apply list.untouched
    intro j hj
    have lt := ((member j).mp hj).1
    simp [added,lt.ne']
  have le : i.val < s.1.size := g.size.symm ▸ i.isLt
  have inside : c.val < s.2.size := (Array.getElem?_eq_some_iff.mp head).choose
  by_cases e : u.tint i = c
  · have notIn : i ∉ xs := fun m => (Nat.lt_irrefl _) ((member i).mp m).1
    refine ⟨i.val,i::xs,?_,.cons ?_ linked,.cons notIn distinct,?_⟩
    · have ent := (Array.getElem?_eq_some_iff.mp head).choose_spec
      simp [added,e,inside,ent]
    · simp [added,e,head,le]
    intro j
    rw [List.mem_cons,member,Nat.lt_succ_iff]
    by_cases eq : j = i
    · subst j
      simp [e]
    have diff : j.val ≠ i.val := Fin.val_injective.ne eq
    simp only [eq,false_or]
    exact and_congr_left (fun _ => by omega)
  · have diff : c.val ≠ (u.tint i).val := Fin.val_injective.ne (Ne.symm e)
    refine ⟨x,xs,?_,linked,distinct,?_⟩
    · simp [added,head,diff.symm]
    intro j
    rw [member]
    apply and_congr_left
    intro same
    have ne : j.val ≠ i.val := Fin.val_injective.ne fun eq => e (eq ▸ same)
    omega

def start (a : Array Meta) (k : ℕ) :=
  Cost.loop k (fun i x => put (i,x)) (a,empty a.size)

theorem Fits.start (ok : Fits a u) (le : k ≤ n) :
    ∃ s, Seed.start a k = ((a,s),27*k+1) ∧ Prefix u k s := by
  induction k with
  | zero => exact ⟨_,rfl,ok.size.symm ▸ Prefix.empty u⟩
  | succ k ih =>
    obtain ⟨s,e,p⟩ := ih (Nat.le_of_succ_le le)
    let i : Fin n := ⟨k,le⟩
    refine ⟨added s u i,?_,p.add i⟩
    unfold Seed.start at e ⊢
    rw [loop_succ,e]
    dsimp only
    have step : put (k,a,s) = ((a,added s u i),25) := put_eq ok s i
    rw [step]
    simp only [Prod.mk.injEq,true_and]
    omega

theorem init_spec (ok : Fits a u) :
    (init a).1.1 = a ∧ Rep u (init a).1.2 ∧ (init a).2 ≤ 7 + 33*n := by
  obtain ⟨s,e,done⟩ := ok.start (k := n) le_rfl
  simp only [start,empty,ok.size] at e
  simp only [init,Cost.bind,Cost.size,extend,alloc,Commit.bounded,ok.size,e]
  exact ⟨trivial,done.done,by omega⟩

end GMP.Panels.Seed
