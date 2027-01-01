import GeneralMatching.Launch.Mates

/-!
前順で祖先の価格の和を伝え、時刻ゼロでの葉の価格とする。
親を持たない節点だけに探索のラベルを格納する。
-/
namespace GM.Launch
open Finset WM Search Owner Alarm Visit Walk
noncomputable section
variable {F : Tree} {K : Cycles} {G : Network} {n m d i e : ℕ} {r : ℕ → ℕ}
  {l : Listing} {M : List ℕ} {b : Files} {t : Atlas} {y : ℕ → ℝ} {p q : Indices}
  {Y : Reals} {S : Nodes}

def level (n : ℕ) (p : Indices) (Y A : Reals) (u : Named) :=
  (if existsAt n p u.1 then Trie.price n A (locate n p u.1) else 0) + Trie.price n Y u.1

def amounts (n : ℕ) (p : Indices) (l : Listing) (Y : Reals) :=
  pass n l (level n p Y)

def row (n : ℕ) (p q : Indices) (Y : Reals) (i : ℕ) : ℕ × Alarm.Card :=
  (i,(if existsAt n p i then none else some (color n q i)),Trie.price n Y i,0)

def cards (n : ℕ) (p q : Indices) (l : Listing) (Y : Reals) : Cards :=
  build n (numbered l) (row n p q Y)

theorem amounts_ok (o : Ordered F K l) (par : IndexOf n p (F.I \ F.R) F.parent)
    (sm : Peel.Short n F.I) (cost : ∀ i ∈ F.I, Trie.price n Y i = y i) :
    RealizesAt n (amounts n p l Y) F.I (F.height y) := by
  apply o.preorder sm
  intro i hi A done
  simp only [level,named,par.test hi sm,cost i hi]
  by_cases hr : i ∈ F.R
  · rw [if_neg (not_not.mpr hr),zero_add,Tree.height_root y hr]
  obtain ⟨hp,hc⟩ := Tree.up hi hr
  rw [if_pos hr,par.child hi hr,Trie.price,Trie.lookup,done _ hp hc,Tree.height_child y hp hc]
  rfl

theorem offset_zero (F : Tree) (s : Paint) (y : ℕ → ℝ) :
    Offset F s y 0 (F.height y) 0 := by
  intro v _
  simp [stride]

theorem cards_ok (o : Ordered F K l) (par : IndexOf n p (F.I \ F.R) F.parent)
    (sm : Peel.Short n F.I) (cost : ∀ i ∈ F.I, Trie.price n Y i = y i) (q : Indices) :
    Aligned n F (color n q) y 0 0 (cards n p q l Y) := by
  have a : Catalog F.I (fun i => (i,description F (color n q) y 0 0 i))
      ((numbered l).map (row n p q Y)) := by
    apply o.keys.map_eq
    intro i hi
    by_cases hr : i ∈ F.R <;> simp [row,description,par.test hi sm,hr,cost i hi,stride]
  refine ⟨fun i hi => (a.table sm).lookup hi _,?_⟩
  intro i hi no
  rw [Alarm.read,cards,build,Trie.lookup,a.absent sm hi no]
  rfl

end
end GM.Launch
