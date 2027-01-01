import GeneralMatching.Grouping.Final

/-!
依存先が先に現れる順での表の作成。一回の走査で親から子へ、
逆順にすると子から親へも使える。
-/
namespace GM
open Finset Peel Marks
noncomputable section

variable {g : Ends} {F : Tree} {G : Network} {K L : Cycles}
  {V E T U S H A B N : Nodes} {n i j e u v : ℕ} {q : List Ports}
  {z : Peel.Record}


open WM

abbrev Bank := Trie.T Money
def pass {α : Type} (n : ℕ) (l : Listing) (f : Trie.T α → Named → α) :=
  l.foldl (fun t a => Trie.put n t (a.1,f t a)) .empty

variable {α : Type} {l : Listing} {f : Trie.T α → Named → α} {a : ℕ → α}

theorem pass_spec (c : Catalog S (named K) l) (sm : Short n S) (R : ℕ → ℕ → Prop)
    (before : l.Pairwise fun x y => ¬ R x.1 y.1)
    (irr : ∀ i ∈ S, ¬ R i i) (bound : ∀ i ∈ S, ∀ j, R i j → j ∈ S)
    (step : ∀ i ∈ S, ∀ t, (∀ j, R i j → Trie.get n t j = some (a j)) → f t (named K i) = a i) :
    RealizesAt n (pass n l f) S a := by
  have all (u v : Listing) (eq : l = u++v) :
      RealizesAt n (pass n u f) (numbered u).toFinset a := by
    induction u using List.reverseRecOn generalizing v with
    | nil => simp [RealizesAt,numbered]
    | append_singleton u x ih =>
      rw [List.append_assoc,List.singleton_append] at eq
      have hu := ih _ eq
      obtain ⟨i,hi,rfl⟩ := c.mem.mp (eq.symm ▸ List.mem_append_right _ List.mem_cons_self)
      have prev (j) (hj : R i j) : j ∈ (numbered u).toFinset := by
        have mem := c.get (bound _ hi _ hj)
        rw [eq,List.mem_append,List.mem_cons] at mem
        rcases mem with mem|mem|mem
        · exact List.mem_toFinset.mpr (List.mem_map_of_mem mem (f:=Prod.fst))
        · have eq' : j = i := congrArg Prod.fst mem
          exact (irr i hi (eq' ▸ hj)).elim
        · rw [eq] at before
          exact ((List.pairwise_cons.mp (List.pairwise_append.mp before).2.1).1 _ mem hj).elim
      intro j hj
      simp only [numbered,List.map_append,List.map_singleton,named,List.toFinset_append,
        List.toFinset_cons,List.toFinset_nil,mem_union,mem_insert,notMem_empty,or_false] at hj
      rw [pass,List.foldl_append,List.foldl_cons,List.foldl_nil,Trie.put]
      change Trie.get n (Trie.set Trie.first n (pass n u f) i (some (f (pass n u f) (named K i)))) j = _
      by_cases he : j = i
      · subst j
        rw [Trie.get_set_self]
        exact congrArg some (step i hi _ (fun j hj => hu _ (prev j hj)))
      · have mem : j ∈ (numbered u).toFinset := hj.resolve_right he
        have hj' : j ∈ S := by
          rw [←c.numbered.indices.2,eq,numbered,List.map_append,List.toFinset_append]
          exact mem_union_left _ mem
        rw [Trie.get_set_ne _ _ _ (sm _ hi) (sm _ hj') he]
        exact hu j mem
  exact c.numbered.indices.2 ▸ all l [] (List.append_nil _).symm

namespace Ordered
variable (x : Ordered F K l) (sm : Short n F.I)
include x sm

theorem preorder
    (step : ∀ i ∈ F.I, ∀ t, (∀ j ∈ F.I, i ∈ F.C j → Trie.get n t j = some (a j)) →
      f t (named K i) = a i) : RealizesAt n (pass n l f) F.I a := by
  refine pass_spec x.list sm (fun i j => j ∈ F.I ∧ i ∈ F.C j)
    (x.before.imp fun h t => h t.2) (fun _ hi h => Tree.child_ne hi h.2 rfl)
    (fun _ _ _ h => h.1) ?_
  exact fun i hi t p => step _ hi t (fun j hj e => p _ ⟨hj,e⟩)

theorem postorder
    (step : ∀ i ∈ F.I, ∀ t, RealizesAt n t (F.C i) a → f t (named K i) = a i) :
    RealizesAt n (pass n l.reverse f) F.I a := by
  have c : Catalog F.I (named K) l.reverse := by
    obtain ⟨w,h,eq,e⟩ := x.list.order
    exact ⟨w.reverse,List.nodup_reverse.mpr h,List.toFinset_reverse.trans eq,by rw [e,List.map_reverse]⟩
  refine pass_spec c sm (fun i j => j ∈ F.C i) (List.pairwise_reverse.mpr x.before)
    (fun _ hi h => Tree.child_ne hi h rfl) (fun _ hi _ hj => F.kids _ hi hj) step

end Ordered
end
end GM

