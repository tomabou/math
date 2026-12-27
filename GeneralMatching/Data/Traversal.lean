import GeneralMatching.Data.Money

/-! 根・枝の列挙と、祖先および子孫についての集計。 -/
namespace GM
open Finset Peel Marks
noncomputable section

variable {g : Ends} {F : Tree} {G : Network} {K L : Cycles}
  {V E T U S H A B N : Nodes} {n i j e u v : ℕ} {q : List Ports}
  {z : Peel.Record}

open WM Move

def rootIds (n : ℕ) (p : Indices) (l : Listing) :=
  (numbered l).filter fun i => !existsAt n p i
def fork (a : Named) := a.2.head?.isSome
def branchIds (l : Listing) := numbered (l.filter fork)

def topStep (n : ℕ) (p t : Indices) (a : Named) :=
  if existsAt n p a.1 then locate n t (locate n p a.1) else a.1
def tops (n : ℕ) (p : Indices) (l : Listing) := pass n l (topStep n p)

def heightStep (n : ℕ) (p : Indices) (w t : Bank) (a : Named) :=
  (if existsAt n p a.1 then coin n t (locate n p a.1) else 0) + coin n w a.1
def heights (n : ℕ) (p : Indices) (l : Listing) (w : Bank) :=
  pass n l (heightStep n p w)

def childSum (n : ℕ) (t : Bank) (l : Ports) :=
  ((verts l).map (coin n t)).sum
def totalStep (n : ℕ) (w t : Bank) (a : Named) :=
  coin n w a.1 + childSum n t a.2
def totals (n : ℕ) (l : Listing) (w : Bank) := pass n l.reverse (totalStep n w)

variable {l : Listing} {p : Indices} {w t : Bank} {a : ℕ → Money}

theorem rootIds_ok (x : Ordered F K l) (par : IndexOf n p (F.I\F.R) F.parent)
    (sm : Short n F.I) : Catalog F.R id (rootIds n p l) :=
  x.keys.mask F.roots (by
    intro i hi; simp [Bool.eq_false_iff,par.has (sm _ hi),hi])

theorem fork_iff (d : Design F G K) (hi : i ∈ F.I) : fork (named K i) ↔ i ∈ F.branch := by
  by_cases hl : i ∈ F.leaves
  · simp [fork,named,d.empty _ hl,Tree.mem_branch,hl]
  have hb := Tree.mem_branch.mpr ⟨hi,hl⟩
  have size := (d.cycle _ hb).size
  exact iff_of_true (by
    unfold fork named
    cases eq : K i <;> simp [eq] at size ⊢) hb

theorem branchIds_ok (x : Ordered F K l) (d : Design F G K) :
    Catalog F.branch id (branchIds l) :=
  (x.list.mask F.branch_sub (fun _ hi => fork_iff d hi)).numbered

theorem RealizesAt.coin (c : RealizesAt n t S a) (hi : i ∈ S) :
    GM.coin n t i = a i := c.price hi

theorem IndexOf.child (par : IndexOf n p (F.I\F.R) F.parent) (hi : i ∈ F.I) (hn : i ∉ F.R) :
    locate n p i = F.parent i := par.get (mem_sdiff.mpr ⟨hi,hn⟩)

theorem childSum_ok (d : Design F G K) (hi : i ∈ F.I) (c : RealizesAt n t (F.C i) a) :
    childSum n t (K i) = ∑ j ∈ F.C i, a j := by
  rw [childSum,(d.child_order hi).sum]
  exact sum_congr rfl (fun _ hj => c.coin hj)

theorem totals_ok (x : Ordered F K l) (d : Design F G K) (sm : Short n F.I)
    (hw : RealizesAt n w F.I a) : RealizesAt n (totals n l w) F.I (total F a) := by
  apply x.postorder sm
  intro i hi t done
  rw [totalStep,named,hw.coin hi,childSum_ok d hi done,total_down _ hi]

theorem IndexOf.test (par : IndexOf n p (F.I\F.R) F.parent)
    (hi : i ∈ F.I) (sm : Short n F.I) : existsAt n p i ↔ i ∉ F.R :=
  (par.has (sm _ hi)).trans (mem_sdiff.trans (and_iff_right hi))

theorem tops_ok (x : Ordered F K l) (par : IndexOf n p (F.I\F.R) F.parent) (sm : Short n F.I) :
    RealizesAt n (tops n p l) F.I F.top := by
  apply x.preorder sm
  intro i hi t done
  simp only [topStep,named,par.test hi sm]
  by_cases hr : i ∈ F.R
  · rw [if_neg (not_not.mpr hr),Tree.own hr]
  obtain ⟨hp,hc⟩ := Tree.up hi hr
  rw [if_pos hr,par.child hi hr,locate,Trie.lookup,done _ hp hc,
    Tree.same hp (Tree.child_in hp hc)]
  rfl

theorem heights_ok (x : Ordered F K l) (par : IndexOf n p (F.I\F.R) F.parent) (sm : Short n F.I)
    (hw : RealizesAt n w F.I a) :
    RealizesAt n (heights n p l w) F.I (F.height a) := by
  apply x.preorder sm
  intro i hi t done
  simp only [heightStep,named,par.test hi sm,hw.coin hi]
  by_cases hr : i ∈ F.R
  · rw [if_neg (not_not.mpr hr),zero_add,Tree.height_root a hr]
  obtain ⟨hp,hc⟩ := Tree.up hi hr
  rw [if_pos hr,par.child hi hr,coin,Trie.price,Trie.lookup,done _ hp hc,Tree.height_child a hp hc]
  rfl

end
end GM

