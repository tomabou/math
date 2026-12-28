import GMP.Cluster.Rake.Tree

/-!
# Counting active slots

Only the left pointers of nonleaves and the right pointers of forks
occur. Their disjoint images are exactly the slots other than the root.
-/

namespace GMP.Cluster.Rake

open Finset

variable {N c x y : ℕ} {a : Slots}

def firsts (N : ℕ) (a : Slots) := (vertices N a).filter (fun x => 0 < (a x).left)
def forks (N : ℕ) (a : Slots) := (vertices N a).filter (fun x => 0 < (a x).right)
def leaves (N : ℕ) (a : Slots) := (vertices N a).filter (fun x => (a x).left = 0)
def unary (N : ℕ) (a : Slots) := (firsts N a).filter (fun x => (a x).right = 0)

theorem Arbor.first (h : Arbor N a) :
    x ∈ firsts N a ↔ Live a x ∧ 0 < (a x).left := by
  rw [firsts,mem_filter,h.member]

theorem Arbor.fork (h : Arbor N a) :
    x ∈ forks N a ↔ Live a x ∧ 0 < (a x).right := by
  rw [forks,mem_filter,h.member]

theorem Arbor.leaf (h : Arbor N a) :
    x ∈ leaves N a ↔ Live a x ∧ (a x).left = 0 := by
  rw [leaves,mem_filter,h.member]

theorem Arbor.single (h : Arbor N a) :
    x ∈ unary N a ↔ Live a x ∧ 0 < (a x).left ∧ (a x).right = 0 := by
  rw [unary,mem_filter,h.first,and_assoc]

theorem Arbor.positive (h : Arbor N a) : 0 < count N a :=
  card_pos.mpr ⟨1,h.member.mpr h.root⟩

theorem Arbor.root_only (h : Arbor N a) (root : (a 1).left = 0) :
    count N a = 1 := by
  have only (x : ℕ) (live : Live a x) : x = 1 := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      rcases (h.bound x live).1.eq_or_lt with rfl|lt
      · rfl
      obtain ⟨y,ch⟩ := h.above _ live lt
      have eq := ih y (h.below _ _ ch).1 ch.1
      subst y
      exact (h.no_child root ch).elim
  have v : vertices N a = {1} := by
    ext x
    rw [h.member,mem_singleton]
    exact ⟨only x,by rintro rfl; exact h.root⟩
  rw [count,v,card_singleton]

theorem Arbor.arcs (h : Arbor N a) :
    (firsts N a).card + (forks N a).card + 1 = count N a := by
  let L := fun x => (a x).left
  let R := fun x => (a x).right
  let A := (firsts N a).image L
  let B := (forks N a).image R
  have left (x) (hx : x ∈ firsts N a) : Child a x (L x) :=
    ⟨(h.first.mp hx).1,(h.first.mp hx).2,.inl rfl⟩
  have right (x) (hx : x ∈ forks N a) : Child a x (R x) :=
    ⟨(h.fork.mp hx).1,(h.fork.mp hx).2,.inr rfl⟩
  have ca : A.card = (firsts N a).card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    exact h.unique x y _ (left x hx) (eq.symm ▸ left y hy)
  have cb : B.card = (forks N a).card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    exact h.unique x y _ (right x hx) (eq.symm ▸ right y hy)
  have sep : Disjoint A B := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,eq⟩ := mem_image.mp hz'
    have hit := h.unique x y _ (left x hx) (eq ▸ right y hy)
    subst y
    exact (h.aligned x (h.fork.mp hy).1 (h.fork.mp hy).2).2 eq.symm
  have down {x y} (ch : Child a x y) : y ∈ (vertices N a).erase 1 := by
    obtain ⟨lt,l⟩ := h.below _ _ ch
    exact mem_erase.mpr ⟨(lt_of_le_of_lt (h.bound _ ch.1).1 lt).ne',h.member.mpr l⟩
  have union : A ∪ B = (vertices N a).erase 1 := by
    ext y
    rw [mem_union]
    constructor
    · rintro (f|f)
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp f
        exact down (left x hx)
      obtain ⟨x,hx,rfl⟩ := mem_image.mp f
      exact down (right x hx)
    intro hy
    obtain ⟨n,m⟩ := mem_erase.mp hy
    have live := h.member.mp m
    obtain ⟨x,ch⟩ := h.above _ live (lt_of_le_of_ne (h.bound _ live).1 (Ne.symm n))
    rcases ch.2 with ⟨pos,e|e⟩
    · exact .inl (mem_image.mpr ⟨x,h.first.mpr ⟨ch.1,e ▸ pos⟩,e.symm⟩)
    exact .inr (mem_image.mpr ⟨x,h.fork.mpr ⟨ch.1,e ▸ pos⟩,e.symm⟩)
  rw [← ca,← cb,← card_union_of_disjoint sep,union,card_erase_add_one (h.member.mpr h.root)]
  rfl

theorem Arbor.formula (h : Arbor N a) :
    count N a + 1 = (unary N a).card + 2*(leaves N a).card := by
  have split (s : Finset ℕ) (f : ℕ → ℕ) :
      (s.filter (fun x => 0 < f x)).card + (s.filter (fun x => f x = 0)).card = s.card := by
    simpa using card_filter_add_card_filter_not (s := s) (p := fun x => 0 < f x)
  have first : (firsts N a).card + (leaves N a).card = count N a :=
    split _ (fun x => (a x).left)
  have eq : (firsts N a).filter (fun x => 0 < (a x).right) = forks N a := by
    ext x
    rw [mem_filter,h.first,h.fork]
    exact ⟨fun ok => ⟨ok.1.1,ok.2⟩,fun ok => ⟨⟨ok.1,(h.aligned _ ok.1 ok.2).1⟩,ok.2⟩⟩
  have both := split (firsts N a) (fun x => (a x).right)
  rw [eq] at both
  have := h.arcs
  unfold unary
  omega

end GMP.Cluster.Rake
