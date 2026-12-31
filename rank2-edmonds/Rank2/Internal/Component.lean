import Rank2.Internal.History

/-! Reverse flooding from a vertex of largest finishing time.
The interval property proves strong connectivity using only
closed sets, without constructing paths in the proof. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut.Scc

variable {V : Type} {E : V → V → Prop} {S T U Y F : Set V} {r : V → ℕ}
    {x y a : V}

def Inside (E : V → V → Prop) (Y S : Set V) :=
  ∀ i ∈ S, ∀ j ∈ Y, E i j → j ∈ S

def Tight (E : V → V → Prop) (Y : Set V) :=
  ∀ S ⊆ Y, Inside E Y S → S.Nonempty → Y ⊆ S

structure Full (E : V → V → Prop) (Y : Set V) : Prop where
  tight : Tight E Y
  maximal : ∀ S, Y ⊆ S → Tight E S → S ⊆ Y

structure Sequence (E : V → V → Prop) (r : V → ℕ) : Prop where
  inj : Function.Injective r
  span : ∀ u v, E u v → ∀ t, r u ≤ r t → r t ≤ r v → Leads E v t

theorem History.result {k : ℕ} (h : History E Set.univ Set.univ r k) :
    Sequence E r :=
  ⟨fun _ _ he => h.inj trivial trivial he,fun _ _ he _ ht hu =>
    h.span _ trivial _ he _ trivial ht (fun _ => hu)⟩

theorem Tight.restrict (h : Tight E U) (hc : Closed E T)
    (hx : x ∈ U) (ht : x ∈ T) : U ⊆ T := by
  have hh : Inside E U (U ∩ T) := fun _ hu _ hv he => ⟨hv,hc _ hu.2 _ he⟩
  exact (h _ Set.inter_subset_left hh ⟨x,hx,ht⟩).trans Set.inter_subset_right

theorem highest [Finite V] (r : V → ℕ) (hs : S.Nonempty) : ∃ x, Highest r S x := by
  classical
  let U := (Set.toFinite S).toFinset
  have hn : U.Nonempty := by simpa [U] using hs
  obtain ⟨x,hx,ht⟩ := Finset.exists_max_image U r hn
  exact ⟨x,by simpa [U] using hx,fun y hy => ht _ (by simpa [U] using hy)⟩

def possible (E : V → V → Prop) (Y : Set V) := {x | ∃ y ∈ Y, E x y}

structure Flood (E : V → V → Prop) (r : V → ℕ) (T Y : Set V) (a : V) : Prop where
  closed : Closed E T
  sub : Y ⊆ T
  cap : Highest r T a
  root : a ∈ Y
  path : ∀ S ⊆ Y, Inside E Y S → S.Nonempty → a ∈ S

namespace Flood

theorem start (hc : Closed E T) (ht : Highest r T a) : Flood E r T {a} a := by
  refine ⟨hc,Set.singleton_subset_iff.mpr ht.1,ht,rfl,?_⟩
  rintro S hs _ ⟨x,hx⟩
  exact (Set.mem_singleton_iff.mp (hs hx)) ▸ hx

theorem add (h : Flood E r T Y a) (hx : x ∈ T) (hp : x ∈ possible E Y) :
    Flood E r T (insert x Y) a := by
  refine ⟨h.closed,Set.insert_subset hx h.sub,h.cap,.inr h.root,?_⟩
  intro S hs hi hn
  have hh : Inside E Y (S ∩ Y) := fun _ hu _ hv he => ⟨hi _ hu.1 _ (.inr hv) he,hv⟩
  suffices hu : (S ∩ Y).Nonempty from (h.path _ Set.inter_subset_right hh hu).1
  obtain ⟨y,hy⟩ := hn
  rcases hs hy with he|hm
  · obtain ⟨v,hv,hv'⟩ := hp
    exact ⟨v,hi _ (he ▸ hy) _ (.inr hv) hv',hv⟩
  · exact ⟨y,hy,hm⟩

theorem outside (h : Flood E r T Y a) (hn : ∀ i ∈ T \ Y, i ∉ possible E Y) :
    Closed E (T \ Y) := by
  intro i hi j he
  exact ⟨h.closed _ hi.1 _ he,fun hj => hn _ hi ⟨j,hj,he⟩⟩

theorem enlarge (h : Flood E r T Y a) (hc : Closed E (T \ Y))
    (hs : S ⊆ Y) (hi : Inside E Y S) :
    Closed E ((T \ Y) ∪ S) := by
  rintro x (hx|hx) y he
  · exact .inl (hc _ hx _ he)
  by_cases hy : y ∈ Y
  · exact .inr (hi _ hx _ hy he)
  · exact .inl ⟨h.closed _ (h.sub (hs hx)) _ he,hy⟩

theorem tight [Finite V] (h : Flood E r T Y a) (hc : Closed E (T \ Y))
    (hr : Sequence E r) : Tight E Y := by
  intro S hs hi hn
  have ha := h.path S hs hi hn
  by_contra hh
  obtain ⟨y,hy⟩ := highest r (Set.sdiff_nonempty.mpr hh)
  let B := {t ∈ Y | r t ≤ r y}
  have hb : B ⊆ Y := fun _ hm => hm.1
  have hy' : y ∈ B := ⟨hy.1.1,le_rfl⟩
  have ha' : a ∉ B := fun h' => hy.1.2
    ((hr.inj (le_antisymm h'.2 (h.cap.2 _ (h.sub hy.1.1)))) ▸ ha)
  have he : ¬ Inside E Y B := fun h' => ha' (h.path _ hb h' ⟨y,hy'⟩)
  unfold Inside at he
  push Not at he
  obtain ⟨u,hu,v,hv,he,hv'⟩ := he
  have hlt : r y < r v := lt_of_not_ge (fun he => hv' ⟨hv,he⟩)
  have hm : v ∈ S := by
    by_contra hn
    exact hlt.not_ge (hy.2 _ ⟨hv,hn⟩)
  have hlead := hr.span _ _ he _ hu.2 hlt.le
  have hy'' := hlead _ (h.enlarge hc hs hi) (.inr hm)
  exact hy.1.2 (hy''.resolve_left (fun h' => h'.2 hy.1.1))

theorem full [Finite V] (h : Flood E r T Y a) (hc : Closed E (T \ Y))
    (hr : Sequence E r) : Full E Y := by
  refine ⟨h.tight hc hr,?_⟩
  intro S hs hi
  have ht := hi.restrict h.closed (hs h.root) h.cap.1
  intro x hx
  by_contra he
  have hm := hi.restrict hc hx ⟨ht hx,he⟩
  exact (hm (hs h.root)).2 h.root

end Flood
end Rank2.Internal.Cut.Scc

