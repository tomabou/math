import GMP.Cluster.Rake.Code

/-!
# Exact transition on physical contraction records
-/

namespace GMP.Cluster.Rake

open GMP.Cost

structure Stored (N c : ℕ) (a : Slots) (p : Journal) (s : State) : Prop where
  current : s.1.1 = c
  capacity : s.1.2.size = N+1
  reserved : s.2.size = 2*N
  slots : ∀ x, slot s x = a x
  read : ∀ i, Valid c i → draft s i = (p i).code

theorem scan_spec (s l r : Stub) (b : ℕ) :
    (scan s l r b).1 = pick s l r b ∧ (scan s l r b).2 ≤ 20 := by
  constructor
  · simp [scan,pick,Cost.bind,Cost.eq,Cost.le,branch,ret,disj,conj,apply_ite Prod.fst]
  simp only [scan,Cost.bind_cost,branchCost,Cost.eq,Cost.le,ret,disj,conj,ite_self]
  split_ifs <;> decide

theorem update_spec (a : Slots) (x y i : ℕ) :
    (update (a x) (a y) y i).1 = replace a x y i ∧
    (update (a x) (a y) y i).2 ≤ 4 := by
  by_cases l : (a x).right = 0 <;> by_cases j : (a x).left = y <;>
    simp [update,Cost.eq,branch,ret,replace,l,j,sibling]

theorem combine_spec (a : Slots) (p : Journal) (x y : ℕ) :
    combine (a x) (a y) (p (a x).id).code (p (a y).id).code =
    ((mergePage p (a x).id (a y).id (rake a x)).code,4) := by
  by_cases l : (a x).right = 0 <;>
    simp [combine,Cost.bind,Cost.add,Cost.eq,branch,ret,mergePage,Page.code,rake,l,Band.join]

variable {N c x y : ℕ} {a : Slots} {p : Journal} {s : State}

theorem Stored.stub (h : Stored N c a p s) (x : ℕ) :
    Cost.read s.1.2 x missing = (a x,1) := Prod.ext (h.slots x) rfl

theorem Stored.record (h : Stored N c a p s) (hi : Valid c x) :
    Cost.read s.2 x spare = ((p x).code,1) := Prod.ext (h.read _ hi) rfl

theorem Stored.target (h : Stored N c a p s) (x b : ℕ) :
    (target s x b).1 = choice a b x ∧ (target s x b).2 ≤ 26 := by
  simp only [Rake.target,Cost.bind,h.stub]
  obtain ⟨eq,cost⟩ := scan_spec (a x) (a (a x).left) (a (a x).right) b
  exact ⟨eq,by omega⟩

def command (c : ℕ) (p : Journal) (a : Slots) (x y : ℕ) : Command :=
  (x,y,c+1,replace a x y (c+1),(mergePage p (a x).id (a y).id (rake a x)).code)

theorem Stored.prepare (h : Stored N c a p s) (hx : Valid c (a x).id) (hy : Valid c (a y).id) :
    (prepare s x y).1 = command c p a x y ∧ (prepare s x y).2 ≤ 20 := by
  obtain ⟨eq,cost⟩ := update_spec a x y (c+1)
  simp only [Rake.prepare,Cost.bind,Cost.add,h.stub,h.record hx,h.record hy,h.current,
    eq,combine_spec,ret]
  exact ⟨rfl,by omega⟩

theorem execute_eq (s : State) (x y i : ℕ) (v : Stub) (d : Draft) :
    execute (s,x,y,i,v,d) =
      (((i,(s.1.2.setIfInBounds x v).setIfInBounds y missing),s.2.setIfInBounds i d),5) := by
  rfl

theorem Stored.run (h : Stored N c a p s) (hx : Valid c (a x).id) (hy : Valid c (a y).id) :
    (contract s x y).1 = (execute (s,command c p a x y)).1 ∧
    (contract s x y).2 ≤ 26 := by
  obtain ⟨eq,cost⟩ := h.prepare hx hy
  simp only [contract,Cost.bind,eq]
  exact ⟨trivial,by change (Rake.prepare s x y).2 + 5 + 1 ≤ _; omega⟩

theorem Stored.contract_preserves (h : Stored N c a p s) (small : c+1 < 2*N)
    (hx : Valid N x) (hy : Valid N y) (ne : x ≠ y)
    (vx : Valid c (a x).id) (vy : Valid c (a y).id) :
    Stored N (c+1) (change a x y (c+1)) (append c p a x y) (contract s x y).1 := by
  rw [(h.run vx vy).1,command,execute_eq]
  have xlt : x < s.1.2.size := by rw [h.capacity]; exact Nat.lt_succ_of_le hx.2
  have ylt : y < (s.1.2.setIfInBounds x (replace a x y (c+1))).size := by
    rw [Array.size_setIfInBounds,h.capacity]
    exact Nat.lt_succ_of_le hy.2
  have top : c+1 < s.2.size := by rwa [h.reserved]
  refine ⟨rfl,by simp [h.capacity],by simp [h.reserved],?_,?_⟩
  · intro j
    simp only [slot,Array.getElem?_setIfInBounds,xlt,ylt,ite_true]
    by_cases eq : j = x
    · subst j
      simp [ne.symm,changed]
    by_cases same : j = y
    · subst j
      simp [change,eq,missing]
    simp only [Ne.symm same,Ne.symm eq,ite_false,unchanged eq same]
    exact h.slots _
  intro i hi
  simp only [draft,Array.getElem?_setIfInBounds,top,ite_true,append]
  rcases hi.2.eq_or_lt with rfl|lt
  · simp [addPage_last]
  simp only [lt.ne',ite_false,addPage_old _ _ (Nat.le_of_lt_succ lt)]
  exact h.read _ ⟨hi.1,Nat.le_of_lt_succ lt⟩

end GMP.Cluster.Rake
