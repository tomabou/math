import GeneralMatching.Peeling.Packing

/-! 次数二の残りから閉路を一つたどる。道の内点には未処理の辺がない。 -/
namespace GM.Peel
open Finset
noncomputable section

variable {g : Ends} {V E S T R U A B H I W : Nodes} {i j a b u v e n k : ℕ}
  {l : Ports} {q : List Ports}

theorem joined_inc (a : g.joins i e j) (v : ℕ) : g.atVertex e v ↔ v = i ∨ v = j := by
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [Ends.atVertex,eq_comm]; aesop

theorem dec_at (he : e ∈ E) (hv : g.atVertex e v) :
    deg g E v = deg g (E.erase e) v + 1 := by
  unfold Ends.atVertex at hv
  rw [deg_erase he,if_pos hv]

theorem dec_off (he : e ∈ E) (a : g.joins i e j) (hi : v ≠ i) (hj : v ≠ j) :
    deg g E v = deg g (E.erase e) v := by
  have ne : ¬g.atVertex e v := by rw [joined_inc a]; tauto
  unfold Ends.atVertex at ne
  rw [deg_erase he,if_neg ne,add_zero]

structure Trail (g : Ends) (R H : Nodes) (i j : ℕ) (l : Ports) : Prop where
  path : Strand g.joins j l i
  start : i ∉ verts l
  atEnd : j ∈ verts l
  once : (verts l).Nodup
  nodup : (ids l).Nodup
  parts : pathE l ∪ H = R
  dis : Disjoint (pathE l) H
  front : deg g H i = 1
  back : deg g H j = 1
  rest : ∀ v ∈ seen g H, v ≠ i → v ≠ j → deg g H v = 2
  inner : ∀ v ∈ verts l, v ∈ seen g H → v = j

theorem trail_start (r : Regular g R) (he : e ∈ R) (a : g.joins i e j) (ne : i ≠ j) :
    Trail g R (R.erase e) i j [(j,e)] := by
  have ix := r _ (mem_seen.mpr ⟨_,he,a.left⟩)
  have jx := r _ (mem_seen.mpr ⟨_,he,a.right⟩)
  refine ⟨.cons a.symm (.nil i),by simp [verts,ne],List.mem_cons_self,by simp [verts],
    by simp [ids],by simp [pathE,ids,insert_erase he],by simp [pathE,ids],?_,?_,?_,?_⟩
  · have := dec_at he a.left; omega
  · have := dec_at he a.right; omega
  · intro v hv vi vj
    rw [←dec_off he a vi vj]
    exact r _ (sub_seen (erase_subset ..) hv)
  · simp [verts]

namespace Trail
variable (h : Trail g R H i j l)
include h

theorem point : i ≠ j := fun eq => h.start (eq.symm ▸ h.atEnd)

theorem edge (he : e ∈ H) : e ∉ ids l :=
  fun hin => disjoint_left.mp h.dis (List.mem_toFinset.mpr hin) he

theorem partition (he : e ∈ H) (v : ℕ) : pathE ((v,e)::l) ∪ H.erase e = R := by
  rw [pathE,ids_cons,List.toFinset_cons,insert_union,←union_insert,insert_erase he]
  exact h.parts

theorem advance (he : e ∈ H) (a : g.joins j e v) (ne : j ≠ v) (hn : v ≠ i) :
    Trail g R (H.erase e) i v ((v,e)::l) := by
  have jz := dec_at he a.left
  have vz := dec_at he a.right
  have vmem := mem_seen.mpr ⟨_,he,a.right⟩
  have vn : v ∉ verts l := fun m => ne (h.inner v m vmem).symm
  refine ⟨.cons a.symm h.path,by simp [hn.symm,h.start],List.mem_cons_self,
    List.nodup_cons.mpr ⟨vn,h.once⟩,List.nodup_cons.mpr ⟨h.edge he,h.nodup⟩,
    h.partition he _,?_,?_,?_,?_,?_⟩
  · simp only [pathE,ids_cons,List.toFinset_cons,disjoint_insert_left]
    exact ⟨notMem_erase _ _,Disjoint.mono_right (erase_subset ..) h.dis⟩
  · rw [←dec_off he a h.point hn.symm]; exact h.front
  · have := h.rest v vmem hn ne.symm; omega
  · intro u hu ui uv
    have uj : u ≠ j := by
      rintro rfl
      have := pos.mpr hu; have := h.back; omega
    rw [←dec_off he a uj uv]
    exact h.rest u (sub_seen (erase_subset ..) hu) ui uj
  · intro u hu hm
    rcases List.mem_cons.mp hu with rfl|ht
    · rfl
    have eq := h.inner _ ht (sub_seen (erase_subset ..) hm)
    subst u
    have := h.back; have := pos.mpr hm; omega

theorem finish (he : e ∈ H) (a : g.joins j e i) :
    Regular g (H.erase e) ∧ Disjoint (pathV ((i,e)::l)) (seen g (H.erase e)) ∧
    (if l.length % 2 = 0 then Ring g.joins (pathV ((i,e)::l)) ((i,e)::l)
      else ¬Independent g R) := by
  have ix : i ∉ seen g (H.erase e) := by
    intro t; have := pos.mpr t; have := h.front; have := dec_at he a.right; omega
  have jx : j ∉ seen g (H.erase e) := by
    intro t; have := pos.mpr t; have := h.back; have := dec_at he a.left; omega
  refine ⟨?_,?_,?_⟩
  · intro u hu
    have ui : u ≠ i := fun eq => ix (eq ▸ hu)
    have uj : u ≠ j := fun eq => jx (eq ▸ hu)
    rw [←dec_off he a uj ui]; exact h.rest _ (sub_seen (erase_subset ..) hu) ui uj
  · apply disjoint_left.mpr
    intro u hu hm
    rcases List.mem_cons.mp (List.mem_toFinset.mp hu) with rfl|hv
    · exact ix hm
    exact jx (h.inner u hv (sub_seen (erase_subset ..) hm) ▸ hm)
  · split
    · next ev =>
      have p := List.length_pos_of_mem h.atEnd
      rw [verts_length] at p
      exact ⟨⟨i,.cons a.symm h.path⟩,List.nodup_cons.mpr ⟨h.start,h.once⟩,
        List.nodup_cons.mpr ⟨h.edge he,h.nodup⟩,rfl,by rw [List.length_cons]; omega,
        by rw [List.length_cons]; omega⟩
    · exact even_block a.symm h.path (h.edge he) (by omega)
        (by rw [←h.partition he i]; exact subset_union_left)

end Trail
end
end GM.Peel
