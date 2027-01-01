import GeneralMatching.Search.Find

/-!
別の始点に達したときの反転。道上の内側では親辺、それ以外の内側では
子辺を出力し、未到達の対と二道を結ぶ辺を加える。
-/
namespace GM.Search
open Finset
noncomputable section
variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}
variable {p q r : Road}


def Matching (B : Board) (M : List ℕ) (d : ℕ) :=
  ∃ S ⊆ B.R, Pairs B.g M S ∧ OnEdges B.E M ∧ B.R.card = d + S.card

def first (s : Paint) (i : ℕ) := (s i).1.getD 0
def second (s : Paint) (i : ℕ) := (s i).2.getD 0

def chosen (s : Paint) (S : Nodes) (j : ℕ) :=
  if j ∈ S then first s j else second s j

def flipSet (p q : Road) := sites p ∪ sites q

def Residual (B : Board) (s : Paint) (a b : ℕ) := B.R \ (free B s \ {a,b})

theorem Trail.incoming (h : Trail B s i p a) (hx : x ∈ feet p ∨ x = a) :
    x = i ∨ ∃ u j f e, Hop B s u j f e x ∧ j ∈ sites p := by
  induction h with
  | stop =>
    exact .inl (hx.resolve_left (by simp))
  | @step i j f e k p a t w ih =>
    rw [feet_cons] at hx
    by_cases he : x = i
    · exact .inl he
    rcases ih (hx.imp_left (fun h => (mem_insert.mp h).resolve_left he)) with rfl|⟨_,_,_,_,b,c⟩
    · exact .inr ⟨_,_,_,_,t,by rw [sites_cons]; exact mem_insert_self ..⟩
    exact .inr ⟨_,_,_,_,b,by rw [sites_cons]; exact mem_insert_of_mem c⟩

theorem Hop.chosen_in (h : Hop B s i j f e k) (hj : j ∈ S) : chosen s S j = e := by
  rw [chosen,if_pos hj,first,h.label]; rfl

theorem Hop.chosen_out (h : Hop B s i j f e k) (hj : j ∉ S) : chosen s S j = f := by
  rw [chosen,if_neg hj,second,h.label]; rfl

theorem Legal.residual (h : Legal B s d) (z : Pivot B s i j a b p q) (ne : a ≠ b) :
    2 ≤ d ∧ B.R.card = (d-2) + (Residual B s a b).card := by
  obtain ⟨u,v⟩ := z.done.resolve_left ne
  have ha : a ∈ free B s := mem_free.mpr ⟨(mem_light.mp z.left.endAt).1,u⟩
  have hb : b ∈ free B s := mem_free.mpr ⟨(mem_light.mp z.right.endAt).1,v⟩
  have sub : ({a,b} : Nodes) ⊆ free B s := insert_subset ha (singleton_subset_iff.mpr hb)
  have le := card_le_card sub
  have k : ({a,b} : Nodes).card = 2 := by simp [ne]
  have le' := card_le_card (show free B s ⊆ B.R from filter_subset ..)
  rw [k,h.count] at le
  rw [h.count] at le'
  rw [Residual,card_sdiff_of_subset (show free B s \ {a,b} ⊆ B.R from sdiff_subset.trans (filter_subset ..)),
    card_sdiff_of_subset sub,k,h.count]
  omega

theorem Forest.deferred (h : Forest B s) (hx : x ∈ far B s) :
    ∃ y ∈ singles B s, B.g.atVertex (first s y) x := by
  obtain ⟨e,i,a,b,c⟩ := h.idle hx
  rcases b.edge with ⟨u,v⟩|⟨u,v⟩
  · exact ⟨x,mem_filter.mpr ⟨hx,by rw [a]; exact u⟩,by rw [first,a]; exact .inl u⟩
  · exact ⟨i,mem_filter.mpr ⟨mem_far.mpr ⟨b.right,far_iff.mpr ⟨_,c⟩⟩,by rw [c]; exact v⟩,
      by rw [first,c]; exact .inr u⟩

theorem Forest.singles_in (h : Forest B s) (hx : x ∈ singles B s) : first s x ∈ B.E := by
  obtain ⟨_,_,a,b,_⟩ := h.idle (mem_filter.mp hx).1
  rw [first,a]; exact b.mem

theorem Forest.use_dark (h : Forest B s) (hx : x ∈ dark B s) (S : Nodes) :
    chosen s S x ∈ B.E ∧ B.g.atVertex (chosen s S x) x := by
  obtain ⟨u,v⟩ := mem_dark.mp hx
  obtain ⟨e,f,eq⟩ := inner_iff.mp v
  obtain ⟨_,_,q⟩ := h.pair _ u _ _ eq
  by_cases hi : x ∈ S
  · rw [q.chosen_in hi]; exact ⟨q.leave.mem,q.leave.edge.left⟩
  · rw [q.chosen_out hi]; exact ⟨q.enter.mem,q.enter.edge.right⟩

theorem Trail.cover_flip (h : Trail B s i p a) (hx : x ∈ feet p ∨ x = a)
    (sub : sites p ⊆ S) (w : Arc B i e j) :
    B.g.atVertex e x ∨ ∃ y ∈ dark B s, B.g.atVertex (chosen s S y) x := by
  rcases h.incoming hx with rfl|⟨_,_,_,_,b,c⟩
  · exact .inl w.edge.left
  · exact .inr ⟨_,b.mid_mem,by rw [b.chosen_in (sub c)]; exact b.leave.edge.right⟩

theorem Pivot.cover_lit (z : Pivot B s i j a b p q) (l : Forest B s)
    (w : Arc B i e j) (hx : x ∈ Residual B s a b) (o : x ∈ light B s) :
    B.g.atVertex e x ∨ ∃ y ∈ dark B s, B.g.atVertex (chosen s (flipSet p q) y) x := by
  by_cases hp : x ∈ feet p ∨ x = a
  · exact z.left.cover_flip hp subset_union_left w
  by_cases hq : x ∈ feet q ∨ x = b
  · exact z.right.cover_flip hq subset_union_right w.symm
  have nf : x ∉ free B s := fun k => (mem_sdiff.mp hx).2
    (mem_sdiff.mpr ⟨k,by simp only [mem_insert,mem_singleton]; tauto⟩)
  obtain ⟨y,f,g,u,t⟩ := l.lift (mem_sdiff.mpr ⟨o,nf⟩)
  have miss : y ∉ flipSet p q := by
    rw [flipSet,mem_union,← z.left.hop_iff t,← z.right.hop_iff t]
    tauto
  exact .inr ⟨_,t.mid_mem,by rw [t.chosen_out miss]; exact t.enter.edge.left⟩


theorem Legal.augment (h : Legal B s d) (w : Arc B i e j) (z : Pivot B s i j a b p q)
    (ne : a ≠ b) {l r : List ℕ} (x : Catalog (singles B s) (first s) l)
    (y : Catalog (dark B s) (chosen s (flipSet p q)) r) :
    2 ≤ d ∧ Matching B (e::(l++r)) (d-2) := by
  obtain ⟨hx,hy⟩ := h.residual z ne
  refine ⟨hx,Residual B s a b,sdiff_subset,Pairs.of_cover ?_ ?_,?_,hy⟩
  · intro v hv
    have hm := (mem_sdiff.mp hv).1
    rw [←union_all B s,mem_union,mem_union] at hm
    rcases hm with (ho|hi)|hf
    · rcases z.cover_lit h.toForest w hv ho with he|⟨u,hu,he⟩
      · exact ⟨_,List.mem_cons_self,he⟩
      · exact ⟨_,List.mem_cons_of_mem _ (List.mem_append_right _ (y.get hu)),he⟩
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_append_right _ (y.get hi)),(h.use_dark hi _).2⟩
    · obtain ⟨u,hu,he⟩ := h.deferred hf
      exact ⟨_,List.mem_cons_of_mem _ (List.mem_append_left _ (x.get hu)),he⟩
  · have := h.halves
    have := h.balance
    have := card_all B s
    rw [List.length_cons,List.length_append,x.length,y.length]
    omega
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact w.mem
    rcases List.mem_append.mp hv with ht|ht
    · obtain ⟨u,hu,rfl⟩ := x.mem.mp ht
      exact h.singles_in hu
    · obtain ⟨u,hu,rfl⟩ := y.mem.mp ht
      exact (h.use_dark hu _).1


end
end GM.Search

