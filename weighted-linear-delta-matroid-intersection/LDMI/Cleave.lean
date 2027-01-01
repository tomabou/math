import LDMI.Border

/-! The split at a used positive cut. Conditional on all perfect
matchings staying on the two sides, rigidity is preserved by transport
along two bijections of index sets. -/

open Finset
namespace LDMI
variable {V K : Type*} [DecidableEq V] [Field K] {A B : Mat V K}
  {P S T H : Finset V} {m n c : V → V} {b t x y i j : V}
  {G D : V → V → Prop}
set_option linter.unusedSectionVars false

def transposed (c m : V → V) := fun i => c (m (c i))

theorem Match.transport (h : Match G S m) (z : Function.Involutive c)
    (e : ∀ i, i ∈ T ↔ c i ∈ S)
    (edges : ∀ i ∈ T, ∀ j ∈ T, G (c i) (c j) → D i j) :
    Match D T (transposed c m) := by
  have sub : ∀ i ∈ T, transposed c m i ∈ T := by
    intro i hi
    rw [e,transposed,z _]
    exact h.mem ((e _).mp hi)
  refine ⟨⟨fun i => sub i,?_,?_⟩,fun i hi => edges _ hi _ (sub i hi) ?_⟩
  · intro i hi
    simp only [transposed,z _,h.inv ((e _).mp hi)]
  · intro i hi q
    apply h.ne ((e _).mp hi)
    simpa only [transposed,z _] using congrArg c q
  · rw [transposed,z _]; exact h.edge ((e _).mp hi)

theorem Rigid.transport (h : Rigid G S m) (z : Function.Involutive c)
    (e : ∀ i, i ∈ T ↔ c i ∈ S)
    (edges : ∀ i ∈ T, ∀ j ∈ T, D i j ↔ G (c i) (c j)) :
    Rigid D T (transposed c m) := by
  refine ⟨h.1.transport z e fun _ hi _ hj => (edges _ hi _ hj).mpr,?_⟩
  intro n hn i hi
  have rev : ∀ i, i ∈ S ↔ c i ∈ T := by intro i; rw [e,z _]
  have a := hn.transport (D := G) z rev (fun i hi j hj => by
    rw [edges _ ((rev _).mp hi) _ ((rev _).mp hj),z _,z _]; exact id)
  have b := congrArg c (h.2 _ a _ ((e _).mp hi))
  simpa only [transposed,z _] using b

theorem Rigid.join (p : Rigid G S m) (q : Rigid G T n)
    (d : Disjoint S T) (cl : ∀ l, Match G (S ∪ T) l → Paired l S) :
    Rigid G (S ∪ T) (LDMI.join S m n) := by
  refine ⟨p.1.join q.1 d,?_⟩
  intro l hl i hi
  have a := cl l hl
  have b := hl.toPaired.sdiff a
  rw [show (S ∪ T) \ S = T by grind] at b
  rcases mem_union.mp hi with hi|hi
  · rw [LDMI.join,if_pos hi]; exact p.2 _ (hl.restrict subset_union_left a) _ hi
  · rw [LDMI.join,if_neg (disjoint_left.mp d.symm hi)]
    exact q.2 _ (hl.restrict subset_union_right b) _ hi

theorem Rigid.relabel (a : Alt A) (g : Alt B) (h : Rigid (Edge A) (insert y S) m)
    (ny : y ∉ S) (nt : t ∉ S)
    (same : ∀ i ∈ S, ∀ j ∈ S, B i j = A i j) (row : ∀ i ∈ S, B t i = A y i) :
    Rigid (Edge B) (insert t S) (transposed (link y t id) m) := by
  have z : Function.Involutive (link y t id) := by intro i; unfold link; simp; grind
  have f : ∀ i ∈ S, link y t id i = i := fun _ hi => link_off ny nt hi
  refine h.transport z (fun i => by unfold link; simp; grind) ?_
  intro i hi j hj
  unfold Edge
  rcases mem_insert.mp hi with rfl|ui <;> rcases mem_insert.mp hj with rfl|uj
  · rw [link_r,g.diag,a.diag]
  · rw [link_r,f _ uj,row _ uj]
  · rw [link_r,f _ ui,g.skew,row _ ui,a.skew y,neg_neg]
  · rw [f _ ui,f _ uj,same _ ui _ uj]

def cleave (A : Mat V K) (H : Finset V) (x y b t : V) :=
  border A b t (fun i => if i ∈ H then 0 else A x i) (fun i => if i ∈ H then A y i else 0) 0

def redirect (P H : Finset V) (m : V → V) (x b t : V) :=
  join (insert t (P ∩ H)) (transposed (link (m x) t id) m) (transposed (link x b id) m)

theorem Rigid.cleave (a : Alt A) (h : Rigid (Edge A) P m)
    (p : ports (P ∩ H) m = {x})
    (nb : b ∉ P) (nt : t ∉ P) (ne : b ≠ t)
    (cl : ∀ n, Match (Edge (LDMI.cleave A H x (m x) b t)) (insert b (insert t P)) n →
      Paired n (insert t (P ∩ H))) :
    Rigid (Edge (LDMI.cleave A H x (m x) b t)) (insert b (insert t P))
      (redirect P H m x b t) := by
  have hx : x ∈ ports (P ∩ H) m := by rw [p]; simp
  obtain ⟨hx,nx⟩ := (h.1.toPaired.port_iff inter_subset_left).mp hx
  obtain ⟨u,v⟩ := mem_inter.mp hx
  have y := h.1.mem u
  have inside : Paired m (insert (m x) (P ∩ H)) := by
    have old := h.1.toPaired.inner (show P ∩ H ⊆ P from inter_subset_left)
    rw [p] at old
    have both := (h.1.toPaired.pair u).union old
    rwa [show ({x,m x} : Finset V) ∪ ((P ∩ H) \ {x}) = insert (m x) (P ∩ H) by grind] at both
  have outside : Paired m (insert x (P \ H)) := by
    have old := h.1.toPaired.sdiff inside
    have both := (h.1.toPaired.pair u).union old
    rwa [show ({x,m x} : Finset V) ∪ (P \ insert (m x) (P ∩ H)) = insert x (P \ H) by grind] at both
  let C := LDMI.cleave A H x (m x) b t
  have g : Alt C := a.border ne _ _ _
  have same : ∀ i ∈ P, ∀ j ∈ P, C i j = A i j := fun _ hi _ hj =>
    border_old a (by grind) (by grind) (by grind) (by grind)
  have inner := (h.restrict (by grind) inside).relabel (t := t) a g nx (by grind)
    (fun _ hi _ hj => same _ (mem_inter.mp hi).1 _ (mem_inter.mp hj).1) (by
      intro i hi
      unfold C LDMI.cleave
      rw [border_t ne (by grind) (by grind),if_pos (mem_inter.mp hi).2])
  have outer := (h.restrict (by grind) outside).relabel (t := b) a g (by grind) (by grind)
    (fun _ hi _ hj => same _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1) (by
      intro i hi
      unfold C LDMI.cleave
      rw [border_b (by grind) (by grind),if_neg (mem_sdiff.mp hi).2])
  have eq : insert t (P ∩ H) ∪ insert b (P \ H) = insert b (insert t P) := by grind
  rw [← eq]
  exact inner.join outer (by grind) (by rw [eq]; exact cl)

end LDMI
