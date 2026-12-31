import Rank2.Internal.Narrow

/-! A layer consists of the maximal split sides contained in an
arbitrary set P. Each side is indexed by its first vertex. The
refinement need only preserve cuts, without any uncrossing theorem. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {V A : Type} [Monoid A] {G : Web V A}
    {p : Priority G} {P Q R S T U : Set V} {B : V → Set V} {r t x y i j : V}

structure Layer (p : Priority G) (P R : Set V) (B : V → Set V) : Prop where
  base : ∀ r ∈ R, p.Base r (p.parent r) (B r)
  sub : ∀ r ∈ R, B r ⊆ P
  split : ∀ r ∈ R, G.Split (B r)
  unique : ∀ r ∈ R, ∀ t ∈ R, (B r ∩ B t).Nonempty → r = t
  maximal : ∀ U ⊆ P, G.Split U → U.Nonempty → ∃ r ∈ R, U ⊆ B r

def expand (B : V → Set V) (S : Set V) : Set V := {x | ∃ r ∈ S, x ∈ B r}

namespace Layer

theorem empty (p : Priority G) (B : V → Set V) : Layer p ∅ ∅ B := by
  constructor
  · exact fun _ h => False.elim h
  · exact fun _ h => False.elim h
  · exact fun _ h => False.elim h
  · exact fun _ h => False.elim h
  · rintro _ hs _ ⟨u,hu⟩
    exact False.elim (hs hu)

theorem singleton (h : p.Base i j P) (hs : G.Split P) (he : B i = P) :
    Layer p P {i} B := by
  constructor
  · rintro x rfl; rw [he,h.exit]; exact h
  · rintro x rfl; rw [he]
  · rintro x rfl; rw [he]; exact hs
  · rintro x rfl y rfl _; rfl
  · exact fun _ hu _ _ => ⟨i,rfl,he.symm ▸ hu⟩

theorem join (h : Layer p P R B) (k : Layer p Q S B)
    (hd : Disjoint P Q) (hc : ∀ U ⊆ P ∪ Q, G.Split U → U ⊆ P ∨ U ⊆ Q) :
    Layer p (P ∪ Q) (R ∪ S) B := by
  refine ⟨fun r hr => hr.elim (h.base _) (k.base _),?_,
    fun r hr => hr.elim (h.split _) (k.split _),?_,?_⟩
  · rintro r (hr|hr)
    · exact (h.sub _ hr).trans Set.subset_union_left
    · exact (k.sub _ hr).trans Set.subset_union_right
  · rintro r (hr|hr) t (ht|ht) hh
    · exact h.unique _ hr _ ht hh
    · obtain ⟨x,hx,hy⟩ := hh
      exact (Set.disjoint_left.mp hd (h.sub _ hr hx) (k.sub _ ht hy)).elim
    · obtain ⟨x,hx,hy⟩ := hh
      exact (Set.disjoint_left.mp hd (h.sub _ ht hy) (k.sub _ hr hx)).elim
    · exact k.unique _ hr _ ht hh
  · intro U hu hs hn
    rcases hc _ hu hs with hp|hq
    · obtain ⟨r,hr,hh⟩ := h.maximal U hp hs hn
      exact ⟨r,.inl hr,hh⟩
    · obtain ⟨r,hr,hh⟩ := k.maximal U hq hs hn
      exact ⟨r,.inr hr,hh⟩

theorem congr (h : Layer p P R B) {B' : V → Set V} (he : ∀ x ∈ R, B' x = B x) :
    Layer p P R B' := by
  refine ⟨fun x hx => by rw [he _ hx]; exact h.base _ hx,
    fun x hx => by rw [he _ hx]; exact h.sub _ hx,
    fun x hx => by rw [he _ hx]; exact h.split _ hx,?_,?_⟩
  · intro r hr t ht; rw [he _ hr,he _ ht]; exact h.unique _ hr _ ht
  · intro U hu hs hn
    obtain ⟨r,hr,hh⟩ := h.maximal U hu hs hn
    exact ⟨r,hr,by rw [he _ hr]; exact hh⟩

theorem first (h : Layer p P R B) (hr : r ∈ R) : r ∈ B r := (h.base _ hr).mem

theorem before (h : Layer p P R B) (hr : r ∈ R) (hx : x ∈ B r) :
    p.rank r ≤ p.rank x := (h.base _ hr).first.2 _ hx

theorem heads (h : Layer p P R B) : R ⊆ P := fun _ hr => h.sub _ hr (h.first hr)

theorem cover (h : Layer p P R B) (hx : x ∈ P) : x ∈ expand B R := by
  obtain ⟨r,hr,hh⟩ := h.maximal {x} (Set.singleton_subset_iff.mpr hx)
    (G.split_singleton x) ⟨x,rfl⟩
  exact ⟨r,hr,hh rfl⟩

theorem part (h : Layer p P R B) (hs : S ⊆ R) : expand B S ⊆ P := by
  rintro x ⟨r,hr,hx⟩; exact h.sub _ (hs hr) hx

theorem small (h : Layer p P R B) (hs : S ⊆ R) : S ⊆ expand B S :=
  fun r hr => ⟨r,hr,h.first (hs hr)⟩

theorem other (h : Layer p P R B) (hs : S ⊆ R) (ht : t ∈ R) (hx : x ∈ B t)
    (hn : t ∉ S) : x ∉ expand B S := by
  rintro ⟨r,hr,hy⟩
  exact hn ((h.unique _ (hs hr) _ ht ⟨x,hy,hx⟩) ▸ hr)

theorem project (h : Layer p P R B) (hs : S ⊆ R) :
    Projects G (expand B S) S (expand B S)ᶜ := by
  rintro x ⟨r,hr,hx⟩
  have hb := h.base _ (hs hr)
  exact ⟨r,hr,p.parent r,hb.edge,fun y hy =>
    h.split _ (hs hr) r hb.mem _ hb.outside hb.edge x hx y
      (fun h' => hy ⟨r,hr,h'⟩)⟩

end Layer
end Rank2.Internal.Cut

