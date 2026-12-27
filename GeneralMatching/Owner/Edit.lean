import GeneralMatching.Owner.Extend

/-! 露出と縮約に共通する代表表の部分書換え。 -/
namespace GM.Owner
open Finset Search
noncomputable section
variable {F H : Tree} {G : Network} {K : Cycles} {z a b i j k v w e x u n m : ℕ}
  {r : ℕ → ℕ} {p : ℕ → Mark} {S T : Nodes}
open WM
variable {q : Tags} {l : Ports} {p' : Atlas} {y : ℕ → ℝ} {r' : ℕ → ℕ}

abbrev Mode := Bool × ℕ × ℕ
def mark (c : Mode) (i v : ℕ) : Mark :=
  if c.1 then
    if decide (v = c.2.2) then (c.2.1,none) else (i,some c.2.2)
  else (i,none)
def alter (n : ℕ) (q : Tags) (c : Mode) (t : Atlas) (x : Port) :=
  let v := (sizeAt n q x.1).2
  Trie.put n t (v,mark c x.1 v)
def edit (n : ℕ) (q : Tags) (c : Mode) (t : Atlas) (l : Ports) := l.foldl (alter n q c) t

structure Edited (n : ℕ) (r : ℕ → ℕ) (S : Nodes) (c : Mode) (t t' : Atlas) : Prop where
  write : ∀ i ∈ S, pin n t' (r i) = mark c i (r i)
  other : ∀ v < 2^n, (∀ i ∈ S, v ≠ r i) → pin n t' v = pin n t v

variable {t t' : Atlas} {c : Mode}

theorem alter_val (tag : (sizeAt n q i).2 = r i) (t : Atlas) (c : Mode) (e : ℕ)
    (u : r i < 2^n) (w : v < 2^n) :
    pin n (alter n q c t (i,e)) v =
      if v = r i then mark c i (r i) else pin n t v := by
  simp only [alter,tag,Trie.put,pin,Trie.lookup,Trie.get_set _ _ _ u w]
  split <;> rfl

theorem edits (n : ℕ) (q : Tags) (c : Mode) (t : Atlas) (l : Ports)
    (eq : ∀ i ∈ verts l, (sizeAt n q i).2 = r i) (fit : ∀ i ∈ verts l, r i < 2^n)
    (inj : ∀ i ∈ verts l, ∀ j ∈ verts l, r i = r j → i = j) :
    Edited n r (verts l).toFinset c t (edit n q c t l) := by
  induction l generalizing t with
  | nil => exact ⟨by simp [verts],fun _ _ _ => rfl⟩
  | cons x l ih =>
    obtain ⟨i,e⟩ := x
    have p : (sizeAt n q i).2 = r i := eq i List.mem_cons_self
    have s := fit i List.mem_cons_self
    have sub : verts l ⊆ verts ((i,e)::l) := List.subset_cons_of_subset _ (List.Subset.refl _)
    have h := ih (alter n q c t (i,e)) (fun j hj => eq j (sub hj)) (fun j hj => fit j (sub hj))
      (fun j hj k hk => inj j (sub hj) k (sub hk))
    rw [verts_cons,List.toFinset_cons]
    change Edited _ _ _ _ _ (edit n q c (alter n q c t (i,e)) l)
    constructor
    · intro j hj
      by_cases hm : j ∈ (verts l).toFinset
      · exact h.write _ hm
      have je := (mem_insert.mp hj).resolve_right hm
      subst j
      rw [h.other _ s,alter_val p _ _ _ s s,if_pos rfl]
      intro j hj' a
      exact hm ((inj i List.mem_cons_self j (sub (List.mem_toFinset.mp hj')) a).symm ▸ hj')
    · intro v hv f
      rw [h.other _ hv (fun j hj => f j (mem_insert_of_mem hj)),alter_val p _ _ _ s hv,
        if_neg (f _ (mem_insert_self ..))]

theorem fresh_marks (h : Heavy F r) (d : Design F G K) (v : Tagged n F r q)
    (sm : Peel.Short n F.leaves) (hz : z ∈ F.I) (c : Mode) (t : Atlas) :
    Edited n r (F.C z) c t (edit n q c t (K z)) := by
  have eq := (d.child_order hz).indices.2
  have m {i} (hi : i ∈ verts (K z)) : i ∈ F.C z := eq ▸ List.mem_toFinset.mpr hi
  nth_rw 1 [←eq]
  refine edits _ _ _ _ _ ?_ ?_ ?_
  · intro i hi
    unfold sizeAt; rw [RealizesAt.lookup v (F.kids _ hz (m hi))]; rfl
  · exact fun _ hi => sm _ (h.leaf (F.kids z hz (m hi)))
  · exact fun _ ha _ hb e => h.separate hz (m ha) (m hb) e

theorem Edited.preserve (h : Edited n r S c t t') (fit : r i < 2^n)
    (ne : ∀ j ∈ S, r i ≠ r j) : pin n t' (r i) = pin n t (r i) := h.other _ fit ne

end
end GM.Owner

