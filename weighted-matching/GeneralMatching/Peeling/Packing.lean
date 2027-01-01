import GeneralMatching.Peeling.Strip

/-! 互いに頂点を共有しない奇閉路の列。偶閉路の検出には最初の辺だけに値 1 を課す。 -/
namespace GM.Peel
open Finset
noncomputable section

variable {g : Ends} {V E S T R U A B H I W : Nodes} {i j a b u v e n k : ℕ}
  {l : Ports} {q : List Ports}

abbrev pathV (l : Ports) := (verts l).toFinset
abbrev pathE (l : Ports) := (ids l).toFinset

inductive Packing (g : Ends) : Nodes → List Ports → Prop
  | nil : Packing g ∅ []
  | cons {l : Ports} {q E} (cycle : Ring g.joins (pathV l) l)
      (dis : Disjoint (pathV l) (seen g E)) (tail : Packing g E q) :
      Packing g (pathE l ∪ E) (l::q)

theorem seen_union (g : Ends) (E T : Nodes) : seen g (E∪T) = seen g E ∪ seen g T := by
  ext v; simp only [seen,mem_union,image_union]; tauto

theorem ring_seen (h : Ring g.joins S l) : seen g (pathE l) = S := by
  refine Subset.antisymm (seen_sub h.within) ?_
  intro i hi
  obtain ⟨e,k,r,p⟩ := h.point hi
  obtain ⟨j,a,_⟩ := r.uncons
  exact mem_seen.mpr ⟨e,List.mem_toFinset.mpr ((p.map Prod.snd).symm.subset List.mem_cons_self),a.left⟩

theorem seen_sep (d : Disjoint (seen g E) (seen g T)) : Disjoint E T :=
  disjoint_left.mpr fun _ he ht => disjoint_left.mp d (seen_left he) (seen_left ht)

theorem independent_union (h : Independent g E) (k : Independent g T)
    (d : Disjoint (seen g E) (seen g T)) : Independent g (E∪T) := by
  intro w
  obtain ⟨p,hp⟩ := h w
  obtain ⟨r,hr⟩ := k w
  refine ⟨fun i => if i ∈ seen g E then p i else r i,fun e he => ?_⟩
  dsimp only
  rcases mem_union.mp he with ha|ha
  · rw [if_pos (seen_left ha),if_pos (seen_right ha),hp _ ha]
  · rw [if_neg (disjoint_left.mp d.symm (seen_left ha)),
      if_neg (disjoint_left.mp d.symm (seen_right ha)),hr _ ha]

theorem even_block (a : g.joins i e j) (p : Strand g.joins j l i)
    (fresh : e ∉ ids l) (ev : l.length % 2 = 1) (sub : pathE ((i,e)::l) ⊆ E) :
    ¬Independent g E := by
  intro h
  obtain ⟨z,hz⟩ := h (fun v => if v = e then 1 else 0)
  have step := p.jump z fun d hd => by
    have he := hz d (sub (List.mem_toFinset.mpr (List.mem_cons_of_mem _ hd)))
    simpa [show d ≠ e from fun eq => fresh (eq ▸ hd)] using he
  have first := hz e (sub (List.mem_toFinset.mpr List.mem_cons_self))
  simp only [a.eval,if_true] at first
  rw [ev,if_neg (by decide : ¬(1:ℕ) = 0)] at step
  linarith

namespace Packing
variable (h : Packing g E q)
include h

theorem independent : Independent g E := by
  induction h with
  | nil => exact fun _ => ⟨0,by simp⟩
  | cons cycle dis _ ih =>
    exact independent_union cycle.independent ih (by rw [ring_seen cycle]; exact dis)

theorem size : (q.map List.length).sum = E.card := by
  induction h with
  | nil => simp
  | @cons l q E cycle dis _ ih =>
    have d := seen_sep (g:=g) (E:=pathE l) (T:=E) (by rw [ring_seen cycle]; exact dis)
    rw [card_union_of_disjoint d,pathE,cycle.edges,cycle.card,List.map_cons,List.sum_cons,ih]

theorem num : q.length ≤ E.card := by
  induction h with
  | nil => simp
  | @cons l q E cycle dis _ ih =>
    have d := seen_sep (g:=g) (E:=pathE l) (T:=E) (by rw [ring_seen cycle]; exact dis)
    rw [card_union_of_disjoint d,pathE,cycle.edges,cycle.card,List.length_cons]
    have := cycle.size
    omega

end Packing
end
end GM.Peel
