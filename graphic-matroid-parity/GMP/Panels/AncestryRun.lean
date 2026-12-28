import GMP.Panels.AncestryProgress

/-!
# Costed correctness of the entire Euler traversal
-/

namespace GMP.Panels.Ancestry

open GMP.Cost

variable {F : Tree} {d : Input} {c : Chains} {t r : Token}
  {a : Tiles} {l u : Word}

def visit (len i : ℕ) (d : Input) (c : Chains) (t : Token) (a : Tiles) :=
  loopFrom (fun j s => tick (j,s)) len i ((d,c),t,a)

theorem Linked.visit (ok : Fits d) (links : Linked ok.tree ok.tree.size c)
    (path : ok.tree.Follows t u r) (splitAt : ok.tree.tour = l ++ u)
    (ready : Progress ok.tree a l.length) :
    let z := Ancestry.visit u.length l.length d c t a
    z.1.1 = (d,c) ∧ z.1.2.1 = r ∧ Progress ok.tree z.1.2.2 (2*ok.tree.size) ∧
      z.2 ≤ 1+27*u.length := by
  induction u generalizing t l a with
  | nil =>
    rw [List.append_nil] at splitAt
    rw [← splitAt,ok.tree.tour_length] at ready
    exact ⟨rfl,path,ready,le_rfl⟩
  | cons x xs ih =>
    rw [Tree.Follows] at path
    obtain ⟨rfl,rest⟩ := path
    have valid : t.2 < ok.tree.size := Tree.mem_tour.mp (show t ∈ ok.tree.tour by
      rw [splitAt]; exact List.mem_append_right _ List.mem_cons_self)
    have time : ok.tree.tour.idxOf t = l.length := by
      have n := ok.tree.tour_nodup
      rw [splitAt] at n ⊢
      exact position n
    have next : ok.tree.tour = (l++[t]) ++ xs := by simp [splitAt]
    have prog := ready.step valid time
    have recStep := ih rest next (a := stamp ok.tree a t l.length)
      (by simpa only [List.length_append,List.length_singleton] using prog)
    simp only [List.length_append,List.length_singleton] at recStep
    obtain ⟨same,final,cert,cost⟩ := recStep
    obtain ⟨eq,bound⟩ := links.tick ok valid a l.length
    simp only [Ancestry.visit,List.length_cons,loopFrom,eq]
    refine ⟨same,final,cert,?_⟩
    unfold Ancestry.visit at cost
    omega

structure Completed (F : Tree) (a : Tiles) : Prop where
  size : a.size = F.size
  owner : ∀ x < F.size, F.Owns x (tile a x).1
  start : ∀ x < F.size, (tile a x).2.1 = F.start x
  stop : ∀ x < F.size, (tile a x).2.2 = F.stop x

theorem Progress.done (h : Progress F a (2*F.size)) : Completed F a := by
  have before (x) (hx : x < F.size) := (F.bounds hx).1.trans (F.bounds hx).2
  exact ⟨h.size,fun x hx => (h.started _ hx (before x hx)).1,
    fun x hx => (h.started _ hx (before x hx)).2,
    fun x hx => h.finished _ hx (F.bounds hx).2⟩

theorem Linked.tour (ok : Fits d) (links : Linked ok.tree ok.tree.size c) :
    let z := Ancestry.tour ((d,ok.tree.size),c)
    z.1.1 = (d,c) ∧ Completed ok.tree z.1.2.2 ∧ z.2 ≤ 6+57*ok.tree.size := by
  have t := links.visit ok ok.tree.tour_follows (l := []) rfl (Progress.beginning ok.tree)
  rw [ok.tree.tour_length] at t
  obtain ⟨same,_,h,pay⟩ := t
  refine ⟨same,h.done,?_⟩
  change 1 + ((1+3*ok.tree.size) + (Ancestry.visit (2*ok.tree.size) ([] : Word).length d c
    (true,0) (Array.replicate ok.tree.size emptyTile)).2 + 1) + 1 ≤ _
  omega

end GMP.Panels.Ancestry
