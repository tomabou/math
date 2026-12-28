import GMP.Cluster.Order.Diagram

/-!
# Leaf order as an exact encoding of every support

At a fork the left and right children occupy consecutive, disjoint
intervals of ranks. Coverage at the root implies bijectivity because
both the set of leaf slots and the range of ranks are [1,N].
-/

namespace GMP.Cluster.Order

open GMP.Cluster.Rake

structure Permutes (N : ℕ) (g : ℕ → ℕ) : Prop where
  maps : ∀ i, Valid N i → Valid N (g i)
  onto : ∀ r, Valid N r → ∃ i, Valid N i ∧ g i = r

def rank (m : Table) (e : ℕ) := (atNode m e).first

def Encodes (N : ℕ) (m : Table) (r : Page) (u : Node) :=
  (∀ e ∈ r.band.region, Valid N e ∧ u.owns (rank m e)) ∧
    ∀ x, u.owns x → ∃ e ∈ r.band.region, rank m e = x

variable {N H i j e : ℕ} {g : ℕ → ℕ} {p : Journal} {m : Table} {f : Shape}

theorem Permutes.injective (h : Permutes N g) (hi : Valid N i) (hj : Valid N j)
    (eq : g i = g j) : i = j := by
  let A := Set.Icc 1 N
  let : Finite A := (Set.finite_Icc 1 N).to_subtype
  let φ : A → A := fun x => ⟨g x,h.maps x x.2⟩
  have onto : Function.Surjective φ := by
    intro r
    obtain ⟨e,he,hit⟩ := h.onto _ r.2
    exact ⟨⟨e,he⟩,Subtype.ext hit⟩
  have inj : Function.Injective φ := Finite.injective_iff_surjective.mpr onto
  exact congrArg Subtype.val (inj (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) (Subtype.ext eq))

theorem Diagram.lift (d : Diagram N H f p m) (he : Valid N e) : Valid (limit N) e :=
  ⟨he.1,he.2.trans d.tree.room⟩

theorem Diagram.leaf (d : Diagram N H f p m) (he : Valid N e) :
    (atNode m e).left = 0 ∧ (atNode m e).right = 0 ∧
      (atNode m e).past = (atNode m e).first+1 := by
  have a := d.aligned (d.lift he)
  have t := d.tree.catalog.leaf e he
  rw [a.left,a.right,a.size,t.left,t.right,t.size]
  exact ⟨rfl,rfl,rfl⟩

theorem Diagram.encode (d : Diagram N H f p m) (hi : Valid (limit N) i) :
    Encodes N m (p i) (atNode m i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases le_or_gt i N with le|big
    · have v : Valid N i := ⟨hi.1,le⟩
      have one := (d.leaf v).2.2
      have t := d.tree.catalog.leaf i v
      simp only [Encodes,t.singleton,Set.mem_singleton_iff,Node.owns,one,rank]
      constructor
      · rintro e rfl; exact ⟨v,le_rfl,Nat.lt_succ_self _⟩
      exact fun x hx => ⟨i,rfl,by omega⟩
    have q := d.tree.catalog.fork i big hi.2
    obtain ⟨l₁,l₂⟩ := ih _ q.left.2 (q.left_ok hi)
    obtain ⟨r₁,r₂⟩ := ih _ q.right.2 (q.right_ok hi)
    obtain ⟨left,middle,right⟩ := d.split big hi.2
    obtain ⟨_,lv,_⟩ := d.range (q.left_ok hi)
    obtain ⟨_,rv,_⟩ := d.range (q.right_ok hi)
    simp only [Encodes,q.union,Set.mem_union,Node.owns]
    constructor
    · rintro e (mem|mem)
      · obtain ⟨ve,a,b⟩ := l₁ _ mem
        exact ⟨ve,by omega,by omega⟩
      obtain ⟨ve,a,b⟩ := r₁ _ mem
      exact ⟨ve,by omega,by omega⟩
    intro x hx
    rcases lt_or_ge x (atNode m (p i).right).first with low|high
    · obtain ⟨y,hy,eq⟩ := l₂ x ⟨by omega,by omega⟩
      exact ⟨y,.inl hy,eq⟩
    obtain ⟨y,hy,eq⟩ := r₂ x ⟨high,by omega⟩
    exact ⟨y,.inr hy,eq⟩

theorem Diagram.full (d : Diagram N H f p m) :
    (atNode m (limit N)).first = 1 ∧ (atNode m (limit N)).past = N+1 := by
  rw [d.placed.root]
  exact ⟨rfl,by change 1 + (p (limit N)).size = _; rw [d.tree.width, Nat.add_comm]⟩

theorem Diagram.perm (d : Diagram N H f p m) : Permutes N (rank m) := by
  constructor
  · intro i hi
    obtain ⟨lo,a,b⟩ := d.range (d.lift hi)
    exact ⟨lo,by unfold rank; omega⟩
  intro x hx
  obtain ⟨l,r⟩ := d.full
  obtain ⟨i,mem,eq⟩ := (d.encode d.tree.top).2 x
    ⟨l.trans_le hx.1,r.symm ▸ Nat.lt_succ_of_le hx.2⟩
  exact ⟨i,((d.encode d.tree.top).1 _ mem).1,eq⟩

theorem Diagram.owns_iff (d : Diagram N H f p m) (hi : Valid (limit N) i) (he : Valid N e) :
    (atNode m i).owns (rank m e) ↔ e ∈ (p i).band.region := by
  constructor
  · intro hx
    obtain ⟨j,mem,eq⟩ := (d.encode hi).2 _ hx
    exact d.perm.injective ((d.encode hi).1 _ mem).1 he eq ▸ mem
  exact fun mem => ((d.encode hi).1 _ mem).2

end GMP.Cluster.Order
