import GeneralMatching.Blossom.Weave

/-! 交互森の局所条件と、展開で導入した道に沿った帰納法。 -/
namespace GM.Search
open Finset
noncomputable section
variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}

variable {p q : Ports} {m : Port} {P : ℕ → Prop}

def Waiting (B : Board) (s : Paint) (i : ℕ) :=
  ∃ e j, s i = waitFor e ∧ Arc B i e j ∧ s j = waitFor e

def Linked (B : Board) (s : Paint) (i : ℕ) :=
  Waiting B s i ∨ (∃ u f e k, Hop B s u i f e k) ∨ ∃ j f e k, Hop B s i j f e k

theorem Linked.covered (h : Linked B s i) : s i ≠ start := by
  rcases h with ⟨_,_,eq,_⟩|⟨_,_,_,_,a⟩|⟨_,_,_,_,b⟩
  · simp [eq,waitFor,start]
  · simp [a.label,fork,start]
  · simp [b.child,out,start]

theorem Forest.of_linked (l : ∀ i ∈ B.R, s i = start ∨ Linked B s i)
    (g : Ground B s) : Forest B s := by
  refine ⟨?_,?_,?_,g⟩
  · intro i hi e he
    rcases l i hi with h|(⟨u,_,eq,a,b⟩|⟨_,_,_,_,t⟩|⟨_,_,_,_,t⟩)
    · simp [he,waitFor,start] at h
    · obtain rfl : u = e := by simpa [waitFor] using eq.symm.trans he
      exact ⟨_,a,b⟩
    · simp [t.label,fork,waitFor] at he
    · simp [t.child,out,waitFor] at he
  · intro j hj e f he
    rcases l j hj with h|(⟨_,_,eq,_⟩|⟨i,x,y,k,t⟩|⟨_,_,_,_,t⟩)
    · simp [he,fork,start] at h
    · simp [eq,waitFor,fork] at he
    · obtain ⟨rfl,rfl⟩ : y = e ∧ x = f := by simpa [fork] using t.label.symm.trans he
      exact ⟨_,_,t⟩
    · simp [t.child,out,fork] at he
  · intro i hi j he
    rcases l i hi with h|(⟨_,_,eq,_⟩|⟨_,_,_,_,t⟩|⟨v,_,_,_,t⟩)
    · simp [he,out,start] at h
    · simp [eq,waitFor,out] at he
    · simp [t.label,fork,out] at he
    · obtain rfl : v = j := by simpa [out] using t.child.symm.trans he
      exact ⟨_,_,_,t⟩

theorem intervals (h : Strand (Arc B) i q k) (even : q.length % 2 = 0)
    (w : Written s (weave false true m q)) :
    ∀ x ∈ verts q, Waiting B s x := by
  induction q using List.twoStepInduction generalizing i m with
  | nil => simp [verts]
  | singleton => simp at even
  | cons_cons a b q ih =>
    obtain ⟨i',e⟩ := a
    obtain ⟨j',f⟩ := b
    obtain ⟨rfl,j,r,t⟩ := h.head
    obtain ⟨rfl,u,_,h'⟩ := t.head
    have one : s i = waitFor e := w.head.1
    have two : s j = waitFor e := w.head.2.head.1
    simp only [List.length_cons] at even
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨_,_,one,r,two⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨_,_,two,r.symm,one⟩
    exact ih h' (by omega) (m:=(j,f)) w.head.2.head.2 x hx

def Taught (B : Board) (s : Paint) (P : ℕ → Prop) :=
  ∀ i j f e k, Hop B s i j f e k → P k → P i

def Healthy (B : Board) (s : Paint) (P : ℕ → Prop) (i : ℕ) :=
  Linked B s i ∧ (Outer s i → P i)

theorem thread (h : Strand (Arc B) a p b) (even : p.length % 2 = 0)
    (left : Arc B a e k) (right : Arc B i f b)
    (w : Written s (weave true true m (p++[(b,f)]))) (eq : m.2 = e)
    (out_i : s i = out b) (ok : Outer s k) (step : Taught B s P) (base : P k) :
    P i ∧ (∀ x ∈ b::verts p, Healthy B s P x) ∧ Linked B s i := by
  induction p using List.twoStepInduction generalizing a e k m with
  | nil =>
    cases h
    have z : Hop B s i b f e k := ⟨right,left,by rw [←eq]; exact w.head.1,out_i,ok⟩
    refine ⟨step _ _ _ _ _ z base,?_,.inr (.inr ⟨_,_,_,_,z⟩)⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨.inr (.inl ⟨_,_,_,_,z⟩),fun t => (not_outer z.inner t).elim⟩
  | singleton => simp at even
  | cons_cons u v p ih =>
    obtain ⟨a',g⟩ := u
    obtain ⟨j',r⟩ := v
    obtain ⟨rfl,j,a₁,t⟩ := h.head
    obtain ⟨rfl,c,a₂,h'⟩ := t.head
    rw [List.cons_append,List.cons_append] at w
    have z : Hop B s j a g e k :=
      ⟨a₁.symm,left,by rw [←eq]; exact w.head.1,w.head.2.head.1,ok⟩
    have pj := step _ _ _ _ _ z base
    simp only [List.length_cons] at even
    obtain ⟨pi,good,end_i⟩ := ih h' (by omega) a₂.symm (m:=(j,r)) w.head.2.head.2 rfl z.outer pj
    refine ⟨pi,?_,end_i⟩
    intro x hx
    rcases List.mem_cons.mp hx with eq|hx
    · exact good x (List.mem_cons.mpr (.inl eq))
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨.inr (.inl ⟨_,_,_,_,z⟩),fun t => (not_outer z.inner t).elim⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨.inr (.inr ⟨_,_,_,_,z⟩),fun _ => pj⟩
    exact good x (List.mem_cons_of_mem _ hx)

end
end GM.Search

