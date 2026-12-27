import GeneralMatching.Priority.Wire

/-! 閉路の縮約・展開で所属表と予約表を同時に更新する。 -/
namespace GM.Priority
open Finset WM Search Owner
noncomputable section
variable {F H : Tree} {G : Network} {K : Cycles} {z a i j k v w e x u n m : ℕ}
  {r : ℕ → ℕ} {p : ℕ → Mark} {S T : Nodes} {q : Tags} {t : Atlas}
  {b : Sheet} {f : Values} {o : Option Bid} {d : Bid} {τ : ℝ}
variable {l : Ports} {c : Bool} {y : ℕ → ℝ} {r' : ℕ → ℕ}

def keys (n : ℕ) (q : Tags) (l : Ports) :=
  (verts l).map fun i => (sizeAt n q i).2

def adjust (c : Bool) (n : ℕ) (q : Tags) (z : ℕ) (b : Sheet) (l : Ports) :=
  wire c n b (sizeAt n q z).2 (keys n q l)

theorem key_mem (d : Design F G K) (v : Tagged n F r q) (hz : z ∈ F.I) :
    u ∈ keys n q (K z) ↔ ∃ j ∈ F.C z, r j = u := by
  rw [keys,List.mem_map]
  have e (j) : j ∈ verts (K z) ↔ j ∈ F.C z := by
    rw [←List.mem_toFinset,(d.child_order hz).indices.2]
  constructor
  · rintro ⟨j,hj,eq⟩
    have k := (e j).mp hj
    rw [sizeAt,RealizesAt.lookup v (F.kids _ hz k)] at eq
    exact ⟨j,k,eq⟩
  · rintro ⟨j,k,rfl⟩
    exact ⟨j,(e j).mpr k,by rw [sizeAt,RealizesAt.lookup v (F.kids _ hz k)]; rfl⟩

theorem attach (d : Design F G K) (v : Tagged n F r q) (hz : z ∈ F.branch)
    (h : Heavy F r) (sm : Peel.Short n F.leaves)
    (old : ∀ j ∈ F.C z, link (pin n t) (r j) = none ∨ link (pin n t) (r j) = some (r z))
    (root : link (pin n t) (r z) = none) (s : Sync n F.leaves (pin n t) f b) :
    Sync n F.leaves (pin n (switch c n q z t (K z))) f (adjust c n q z b (K z)) := by
  have node := F.branch_sub hz
  have ed := fresh_marks h d v sm node (c,z,r z) t
  have mem := fun u => key_mem (u:=u) d v node
  rw [switch,mode_at v node,adjust,sizeAt,RealizesAt.lookup v node]
  change Sync _ _ _ _ (wire _ _ _ (r z) _)
  suffices a : Rewire n F.leaves (pin n t)
      (pin n (edit n q (c,z,r z) t (K z))) (r z) (keys n q (K z)) c from a.holds sm s
  refine ⟨h.leaf node,?_,⟨root,?_⟩,?_,?_,?_⟩
  · intro u hu
    obtain ⟨j,hj,rfl⟩ := (mem u).mp hu
    exact h.leaf (F.kids _ node hj)
  · obtain ⟨j,hj,e⟩ := h.trunk _ hz
    have val := ed.write j hj
    rw [←e] at val
    rw [link,val]
    cases c <;> simp [Owner.mark]
  · intro u hu
    obtain ⟨j,hj,rfl⟩ := (mem u).mp hu
    exact old j hj
  · intro u hu ne
    obtain ⟨j,hj,rfl⟩ := (mem u).mp hu
    rw [link,ed.write j hj]
    cases c <;> simp [Owner.mark,ne]
  · intro u hu notin
    rw [link,ed.other _ hu,link]
    exact fun j hj eq => notin ((mem u).mpr ⟨j,hj,eq.symm⟩)

theorem Sync.cut (s : Sync n F.leaves (pin n t) f b) (h : Stamped n F r t)
    (o : Unfold F y z) (d : Design F G K) (v : Tagged n F r q) (sm : Peel.Short n F.leaves) :
    Sync n o.tree.leaves (pin n (switch false n q z t (K z))) f (adjust false n q z b (K z)) := by
  change Index F r _ at h
  have root : link (pin n t) (r z) = none := by rw [link,h.root _ o.root]
  rw [Unfold.tree,Tree.Keep.prune_leaves]
  refine attach d v o.branch h.toHeavy sm ?_ root s
  intro j hj
  by_cases eq : r j = r z
  · exact .inl (eq.symm ▸ root)
  exact .inr (by rw [link,h.jump _ (F.roots o.root) _ hj eq])

theorem Sync.join (s : Sync n F.leaves (pin n t) f b) (h : Stamped n F r t)
    (o : Crown F G y S z l) (d : Sound F G K y) (a : Expanded F o.fold.grow r r')
    (v : Tagged n o.fold.grow r' q) (sm : Peel.Short n F.leaves) :
    Sync n o.fold.grow.leaves (pin n (switch true n q z t l)) f (adjust true n q z b l) := by
  change Index F r _ at h
  have hz : z ∈ o.fold.grow.branch :=
    o.fold.branch.symm ▸ mem_union_right _ (o.extra.symm ▸ mem_singleton_self _)
  have old (j) (hj : j ∈ o.fold.grow.C z) : link (pin n t) (r' j) = none := by
    rw [o.children] at hj
    rw [link,a.fixed j (F.roots (o.sub hj)),h.root j (o.sub hj)]
  obtain ⟨j,hj,eq⟩ := a.heavy.trunk _ hz
  have t' := attach (c:=true) (o.sound d).toDesign v hz a.heavy
    (by rw [o.fold.leaves]; exact sm) (fun j hj => .inl (old j hj))
    (by rw [eq]; exact old j hj) (by rw [o.fold.leaves]; exact s : Sync n o.fold.grow.leaves (pin n t) f b)
  rw [makeCycle,if_pos rfl] at t'
  exact t'

end
end GM.Priority

