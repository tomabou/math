import GMP.Near.Sample.Code

/-!
# Values and prices of the sample slots
-/

namespace GMP.Near.Sample

open GMP.Cluster GMP.Cost GMP.Shell

theorem token_eq (t : Tape) (G j : ℕ) : token t G j = (sample t G j,3) := rfl

theorem distinct_spec (j : ℕ) (p a : Token) :
    ((distinct j p a).1 = true ↔ j = 0 ∨ p ≠ a) ∧ (distinct j p a).2 = 11 := by
  simp [distinct,Cost.bind,Cost.eq,conj,neg,disj,Ne,Prod.ext_iff]
  tauto

theorem save_eq (s : Store) (r i : ℕ) :
    save s r i = ((if i ≠ (root s).1 then (r,i) else (0,0)),3) := by
  by_cases eq : i = s.2.1 <;> simp [save,Cost.bind,Cost.eq,branch,ret,eq,root]

theorem leaf_eq (s : Store) (t : Tape) (G j : ℕ) :
    let z := enterLeaf s t G j (sample t G j)
    z.1 = leafCode s t G j ∧ z.2 ≤ 23 := by
  obtain ⟨eq,c⟩ := distinct_spec j (sample t G (j-1)) (sample t G j)
  have read (e) : (leafNode s e).2 = 1 := rfl
  simp only [enterLeaf,Cost.bind,Cost.sub,token_eq,branch,eq,c,read,save_eq,ret,leafCode]
  split <;> simp_all

theorem fork_eq (s : Store) (t : Tape) (G j : ℕ) :
    let z := enterFork s t G j (sample t G j)
    z.1 = gapCode s t G j ∧ z.2 ≤ 43 := by
  have read (e) : (leafNode s e).2 = 1 := rfl
  simp only [enterFork,Cost.bind,Cost.add,token_eq,branch,Cost.eq,Cost.lt,
    read,lca_cost,save_eq,ret,gapCode,pivot]
  by_cases same : (sample t G j).1 = (sample t G (j+1)).1 <;>
    by_cases lt : (sample t G j).2 < (sample t G (j+1)).2 <;> simp [same,lt]

def code (R G : ℕ) (s : Store) (t : Tape) (u : ℕ) :=
  if u = 0 then (0,0) else if u ≤ R then (u-1,(root s).1) else
  let index := u-R-1
  if index%2 = 0 then leafCode s t G (index/2) else gapCode s t G (index/2)

theorem entry_spec (R G : ℕ) (s : Store) (t : Tape) (u : ℕ) :
    let z := entry ((R,G),s,t) u
    z.1 = code R G s t u ∧ z.2 ≤ 61 := by
  have top : (root s).2 = 0 := rfl
  simp only [entry,code,Cost.bind,Cost.sub,Cost.div,Cost.mod,branch,Cost.eq,Cost.le,top,
    token_eq,ret,decide_eq_true_eq]
  by_cases zero : u = 0
  · simp only [zero,ite_true]
    exact ⟨trivial,by decide⟩
  by_cases small : u ≤ R
  · simp only [zero,small,ite_false,ite_true]
    exact ⟨trivial,by decide⟩
  simp only [zero,small,ite_false]
  by_cases even : (u-R-1)%2 = 0
  · obtain ⟨v,c⟩ := leaf_eq s t G ((u-R-1)/2)
    simp only [even,decide_true,ite_true,v]
    exact ⟨trivial,by omega⟩
  obtain ⟨v,c⟩ := fork_eq s t G ((u-R-1)/2)
  simp only [even,decide_false,Bool.false_eq_true,ite_false,v]
  exact ⟨trivial,by omega⟩

theorem capacity_eq (R G : ℕ) (s : Store) (t : Tape) :
    capacity ((R,G),s,t) = (slots R t.size G+1,13) := rfl

structure Stored (s : Store) (t : Tape) (R G : ℕ) (a : Tape) : Prop where
  size : a.size = slots R t.size G+1
  get : ∀ u < a.size, item a u = code R G s t u

theorem allocate_spec (R G : ℕ) (s : Store) (t : Tape) :
    let z := allocate ((R,G),s,t)
    Stored s t R G z.1 ∧ z.2 ≤ 85+68*slots R t.size G := by
  obtain ⟨sz,get,cost⟩ := fill_spec (n := slots R t.size G+1) (g := entry ((R,G),s,t))
    (0,0) (fun u _ => (entry_spec R G s t u).2)
  simp only [allocate,Cost.bind,capacity_eq]
  refine ⟨⟨sz,?_⟩,by omega⟩
  intro u hu
  rw [item,get u (hu.trans_eq sz),Option.getD_some,(entry_spec R G s t u).1]

end GMP.Near.Sample
