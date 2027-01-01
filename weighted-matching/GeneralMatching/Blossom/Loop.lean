import GeneralMatching.Blossom.Simple

/-! 共通祖先までの二道を逆向きにつないで奇閉路を作る。 -/
namespace GM.Search
open Finset
noncomputable section
variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}
variable {p q r : Road}

def upPair (x : Slab) : Ports := [(x.1,x.2.2.1),(x.2.1,x.2.2.2.1)]
def downPair (x : Slab) : Ports := [(x.2.2.2.2,x.2.2.2.1),(x.2.1,x.2.2.1)]
def rise (p : Road) := p.flatMap upPair
def fall (q : Road) := q.reverse.flatMap downPair
def around (p q : Road) (j e : ℕ) : Ports := rise p ++ (fall q ++ [(j,e)])
def circle (a : ℕ) (p q : Road) := insert a (zone p ∪ zone q)

@[simp] theorem rise_cons (x : Slab) (p : Road) : rise (x::p) = upPair x ++ rise p := rfl
@[simp] theorem fall_cons (x : Slab) (p : Road) : fall (x::p) = fall p ++ downPair x := by
  simp only [fall,List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem path_length (p : Road) :
    (rise p).length = 2*p.length ∧ (fall p).length = 2*p.length := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons x p ih =>
    rw [rise_cons,fall_cons,List.length_append,List.length_append,ih.1,ih.2]
    simp [upPair,downPair]; omega

theorem around_length (p q : Road) (j e : ℕ) :
    (around p q j e).length = 2*(p.length+q.length)+1 := by
  simp [around,(path_length p).1,(path_length q).2]; omega

theorem Trail.strands (h : Trail B s i p a) :
    Strand (Arc B) i (rise p) a ∧ Strand (Arc B) a (fall p) i := by
  induction h with
  | stop => exact ⟨.nil _,.nil _⟩
  | step w _ ih =>
    rw [fall_cons]
    exact ⟨.cons w.enter (.cons w.leave ih.1),
      ih.2.append (.cons w.leave.symm (.cons w.enter.symm (.nil _)))⟩

theorem rise_verts (p : Road) : (verts (rise p)).toFinset = zone p := by
  induction p with
  | nil => simp [rise,zone,verts]
  | cons x p ih =>
    rw [rise_cons,verts_append,List.toFinset_append,ih]
    ext
    simp [upPair,zone,verts]; tauto

theorem Trail.fall_verts (h : Trail B s i p a) :
    insert i (verts (fall p)).toFinset = insert a (zone p) := by
  induction h with
  | stop => simp [fall,zone,verts]
  | @step i j f e k p a t w ih =>
    rw [fall_cons,verts_append,List.toFinset_append]
    ext x
    have eq := Finset.ext_iff.mp ih x
    simp only [List.mem_toFinset,mem_insert,zone,mem_union] at eq
    simp only [mem_insert,mem_union,List.mem_toFinset,zone,feet_cons,sites_cons,downPair,
      verts_cons,List.mem_cons,show verts [] = [] from rfl,List.not_mem_nil]
    tauto

theorem Trail.end_free (h : Trail B s i p a) (l : Forest B s) : a ∉ zone p := by
  intro ha
  rcases mem_union.mp ha with h1|h2
  · exact h.excludes l h1
  · exact disjoint_left.mp disjoint h.endAt (h.under h2)

theorem Pivot.loop_size (h : Pivot B s i j a a p q) (l : Forest B s) :
    (circle a p q).card = 2*(p.length+q.length)+1 := by
  rw [circle,card_insert_of_notMem (fun h' =>
    (mem_union.mp h').elim (h.left.end_free l) (h.right.end_free l)),h.size l]

theorem Pivot.covers (h : Pivot B s i j a a p q) (e : ℕ) :
    (verts (around p q j e)).toFinset = circle a p q := by
  rw [around,verts_append,verts_append,List.toFinset_append,List.toFinset_append,rise_verts]
  ext x
  have eq := Finset.ext_iff.mp h.right.fall_verts x
  simp only [mem_insert,List.mem_toFinset] at eq
  simp only [mem_union,mem_insert,List.mem_toFinset,verts_cons,List.mem_cons,circle,
    show verts [] = [] from rfl,List.not_mem_nil]
  tauto

theorem Pivot.loop (h : Pivot B s i j a a p q) (l : Forest B s) (w : Arc B j e i) :
    Ring (Arc B) (circle a p q) (around p q j e) := by
  have closed := h.left.strands.1.append (h.right.strands.2.append (.cons w (.nil _)))
  have le : 3 ≤ (around p q j e).length := by
    rw [around_length]
    by_contra! small
    have p0 : p = [] := List.length_eq_zero_iff.mp (by omega)
    have q0 : q = [] := List.length_eq_zero_iff.mp (by omega)
    have hi := h.left.first
    have hj := h.right.first
    simp [p0] at hi
    simp [q0] at hj
    exact w.ne (hj.trans hi.symm)
  have nd := nodup_of_size (h.covers e) (by rw [h.loop_size l,around_length])
  exact ⟨⟨_,closed⟩,nd,simple closed nd le,h.covers _,by rw [around_length]; omega,le⟩

end
end GM.Search

