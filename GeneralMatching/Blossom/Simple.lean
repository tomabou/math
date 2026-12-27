import GeneralMatching.Augment.Reverse

/-! 頂点の重複がない長さ三以上の閉路では同じ辺は二度現れない。 -/
namespace GM.Search
open Finset
noncomputable section
variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}
variable {p q r : Road}

variable {l r : Ports}

theorem Arc.sides (h : Arc B i e j) (u : Arc B a e b) : a = i ∨ a = j := by
  rcases h.edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases u.edge.left with h|h <;> subst a <;> simp

theorem fresh_head (w : Strand (Arc B) i ((i,e)::l) i)
    (nd : (verts ((i,e)::l)).Nodup) (large : 3 ≤ ((i,e)::l).length) : e ∉ ids l := by
  rcases l with _ | ⟨⟨j,f⟩,(_ | ⟨⟨k,g⟩,l⟩)⟩
  · contradiction
  · contradiction
  obtain ⟨_,j',a,v⟩ := w.head
  obtain ⟨rfl,k',b,u⟩ := v.head
  obtain ⟨rfl,_⟩ := u.head
  obtain ⟨ni,tail⟩ := List.nodup_cons.mp nd
  obtain ⟨nj,_⟩ := List.nodup_cons.mp tail
  intro h
  rcases List.mem_cons.mp h with rfl|h
  · exact ni (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl (a.symm.unique b))))
  obtain ⟨_,hx,_,_,c⟩ := u.link h
  rcases a.sides c with rfl|rfl
  · exact ni (List.mem_cons_of_mem _ hx)
  · exact nj hx

theorem simple (w : Strand (Arc B) i l i) (nd : (verts l).Nodup) (large : 3 ≤ l.length) :
    (ids l).Nodup := by
  have each : ∀ (r : Ports) (v e : ℕ) (t : Ports), l = r ++ (v,e)::t → e ∉ ids t := by
    intro r v e t eq
    subst l
    obtain ⟨x,a,b⟩ := w.unappend
    have u := b.append a
    obtain rfl := b.head.1
    have perm := List.perm_append_comm (l₁:=r) (l₂:=(x,e)::t)
    have miss := fresh_head u ((perm.map Prod.fst).nodup_iff.mp nd) (perm.length_eq ▸ large)
    exact fun h => miss (by change e ∈ ids (t++r); rw [ids_append]; exact List.mem_append_left _ h)
  clear w nd large
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨v,e⟩ := a
    exact List.nodup_cons.mpr ⟨each [] _ _ _ rfl,ih (fun r a b t eq =>
      each ((v,e)::r) a b t (by rw [List.cons_append,eq]))⟩

theorem nodup_of_size (h : (verts l).toFinset = S) (le : l.length ≤ S.card) :
    (verts l).Nodup := by
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(verts l : Multiset ℕ))).mp
  change (verts l).toFinset.card = (verts l).length
  exact le_antisymm (List.toFinset_card_le _) (by rw [h,verts_length]; exact le)

end
end GM.Search

