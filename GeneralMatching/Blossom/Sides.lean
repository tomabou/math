import GeneralMatching.Blossom.Contract

/-! 内側の閉路の入口と出口の間で偶数長の側を選ぶ。 -/
namespace GM.Search
open Finset
noncomputable section
variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}

variable {l r p q : Ports}

def flipPort (a : Port) (z : ℕ × Ports) := (a.1,(z.1,a.2)::z.2)
def back (j : ℕ) (l : Ports) : Ports := (l.foldr flipPort (j,[])).2.reverse

theorem back_length (j : ℕ) (l : Ports) : (back j l).length = l.length := by
  simp only [back,List.length_reverse]
  induction l with
  | nil => rfl
  | cons a l ih => simp [flipPort,ih]

theorem fromEnd (h : Strand (Arc B) i l j) :
    (l.foldr flipPort (j,[])).1 = i := by
  cases h <;> rfl

theorem reverse_walk (h : Strand (Arc B) i l j) :
    Strand (Arc B) j (back j l) i ∧
    insert i (verts (back j l)).toFinset = insert j (verts l).toFinset := by
  induction h with
  | nil => exact ⟨.nil _,rfl⟩
  | @cons i e j k l t h ih =>
    have eq : back k ((i,e)::l) = back k l ++ [(j,e)] := by
      simp only [back,List.foldr_cons,flipPort,fromEnd h,List.reverse_cons]
    rw [eq]
    refine ⟨ih.1.append (.cons t.symm (.nil _)),?_⟩
    ext x
    have hv := Finset.ext_iff.mp ih.2 x
    simp only [mem_insert, List.mem_toFinset] at hv
    simp only [verts_append,verts_cons,mem_insert,List.mem_toFinset,List.mem_append,List.mem_cons,
      show verts [] = [] from rfl,List.not_mem_nil]
    tauto

def direct (l : Ports) : Bool := decide ((l.length/2)*2 = l.length)

def side (i j : ℕ) (l : Ports) :=
  let r := splitAt j (turn i l)
  if direct r.1 then (r.1,r.2.tail) else (back i r.2,r.1.tail)

structure Detour (B : Board) (S : Nodes) (i j : ℕ) (p q : Ports) : Prop where
  trail : Strand (Arc B) i p j
  even : p.length % 2 = 0
  rest : ∃ a b, Strand (Arc B) a q b
  pairs : q.length % 2 = 0
  cover : insert j ((verts p).toFinset ∪ (verts q).toFinset) = S
  length : S.card = p.length + q.length + 1

theorem side_bound (i j : ℕ) (l : Ports) : (side i j l).1.length + (side i j l).2.length ≤ l.length := by
  have := (splitAt_length j (turn i l)).trans (turn_length i l)
  unfold side; dsimp only
  split <;> simp only [back_length,List.length_tail] <;> omega

theorem side_of_split (h : Ring (Arc B) S (p++(j,e)::q)) (first : Strand (Arc B) i p j)
    (last : Strand (Arc B) j ((j,e)::q) i) :
    let z := if direct p then (p,q) else (back i ((j,e)::q),p.tail)
    Detour B S i j z.1 z.2 := by
  have eq := h.covers
  have length := h.card
  have odd := h.odd
  rw [verts_append,verts_cons,List.toFinset_append,List.toFinset_cons] at eq
  simp only [List.length_append,List.length_cons] at length odd
  dsimp only
  unfold direct; simp only [decide_eq_true_eq]
  split
  · obtain ⟨_,a,_,w⟩ := last.head
    refine ⟨first,by dsimp only; omega,⟨_,_,w⟩,by dsimp only; omega,?_,by dsimp only; omega⟩
    rw [←eq]
    ext x; simp only [mem_insert,mem_union]; tauto
  · rename_i neg
    rcases p with _|⟨⟨a,f⟩,p⟩
    · simp_all only [List.length_nil,Nat.zero_div,Nat.zero_mul,not_true_eq_false]
    obtain ⟨rfl,b,_,w⟩ := first.head
    obtain ⟨rev,re⟩ := reverse_walk last
    simp only [List.length_cons] at length odd neg
    refine ⟨rev,by rw [back_length,List.length_cons]; omega,⟨_,_,w⟩,?_,?_,?_⟩
    · simp only [List.tail_cons]; omega
    · rw [←eq,verts_cons,List.toFinset_cons]
      ext x
      have a := Finset.ext_iff.mp re x
      simp only [verts_cons,List.toFinset_cons,mem_insert] at a
      simp only [List.tail_cons,mem_insert,mem_union]
      tauto
    · simp only [back_length,List.length_cons,List.tail_cons]; omega

theorem side_spec (h : Ring (Arc B) S l) (hi : i ∈ S) (hj : j ∈ S) :
    Detour B S i j (side i j l).1 (side i j l).2 := by
  obtain ⟨f,r,eq,w,_⟩ := h.turn hi
  obtain ⟨x,t⟩ := w.closed
  obtain rfl := t.head.1
  obtain ⟨p,e,q,eq',he⟩ := splitAt_spec w.once (w.mem.mpr hj)
  rw [side,eq,he]; dsimp only
  rw [eq'] at w t
  obtain ⟨u,a,b⟩ := t.unappend
  have h' := b.head.1
  subst u
  exact side_of_split w a b

end
end GM.Search

