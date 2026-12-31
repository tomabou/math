import Rank2.Internal.Section

/-! The complete decomposition certificate is a vector giving the
owner of each vertex except the anchor. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {V A : Type} [Monoid A] {G : Web V A}
    {p : Priority G} {P Q R S T U : Set V} {B : V → Set V} {r t x y i j o : V}
    {f f' : V → V} {D : Set V → Prop}

namespace Works

theorem empty (p : Priority G) (o) (f) : Works p o ∅ f := by
  have he : child ∅ f o = ∅ := by ext x; simp [child]
  refine ⟨fun _ => ∅,fun h => h,fun _ h => False.elim h,?_,fun _ h => False.elim h,
    fun _ h => False.elim h⟩
  rw [he]
  exact Layer.empty _ _

theorem congr (h : Works p o P f) (hf : ∀ x ∈ P, f' x = f x) :
    Works p o P f' := by
  obtain ⟨B,hb⟩ := h
  exact ⟨B,hb.congr hf (fun _ _ => rfl)⟩

theorem join (h : Works p o P f) (k : Works p o Q f)
    (hd : Disjoint P Q) (hc : ∀ U ⊆ P ∪ Q, G.Split U → U ⊆ P ∨ U ⊆ Q) :
    Works p o (P ∪ Q) f := by
  classical
  obtain ⟨B,hb⟩ := h
  obtain ⟨B',hb'⟩ := k
  let R := fun x => if x ∈ P then B x else B' x
  have h₁ : Section p o P f R := hb.congr (fun _ _ => rfl) (fun x hx => ite_eq_left hx)
  have h₂ : Section p o Q f R := hb'.congr (fun _ _ => rfl)
    (fun x hx => ite_eq_right (Set.disjoint_left.mp hd.symm hx))
  exact ⟨R,h₁.join h₂ hd hc⟩

theorem add (h : Works p i (P \ {i}) f) (hp : p.Base i j P) (hs : G.Split P)
    (ho : o ∉ P) (hf : f i = o) : Works p o P f := by
  classical
  obtain ⟨B,hb⟩ := h
  let R := fun x => if x = i then P else B x
  have h' : Section p i (P \ {i}) f R := hb.congr (fun _ _ => rfl)
    (fun x hx => ite_eq_right hx.2)
  exact ⟨R,h'.add hp hs ho hf (ite_eq_left rfl)⟩

end Works

theorem Section.parts [Finite V] (h : Section p o P f B) (hc : Composes G D)
    (ha : ∀ i ∈ P, ∀ C, Group G i (p.parent i) (child P f i) C →
      Central G i (p.parent i) C → Atomic G (rim i (p.parent i) C) →
        D (rim i (p.parent i) C)) {i : V} (hi : i ∈ P) : D (insert (p.parent i) (B i)) := by
  have hs := h.shell _ hi
  apply hs.parts hc (ha _ hi)
  intro r hr
  have he : B r ⊂ B i := by
    refine (Set.ssubset_iff_of_subset ((hs.layer.sub _ hr).trans Set.sdiff_subset)).mpr ?_
    exact ⟨i,hs.base.mem,fun h' => (hs.layer.sub _ hr h').2 rfl⟩
  have hlt := Set.ncard_lt_ncard he
  exact h.parts hc ha hr.1
termination_by (B i).ncard

def body (p : Priority G) : Set V := {p.root}ᶜ

theorem Works.parts [Finite V] (h : Works p p.root (body p) f) (hc : Composes G D)
    (ht : D {p.root})
    (ha : ∀ i ∈ body p, ∀ C, Group G i (p.parent i) (child (body p) f i) C →
      Central G i (p.parent i) C → Atomic G (rim i (p.parent i) C) →
        D (rim i (p.parent i) C)) : D Set.univ := by
  by_cases hn : (body p).Nonempty
  · obtain ⟨B,hb⟩ := h
    obtain ⟨i,hi,hsub⟩ := hb.top.maximal _ Set.Subset.rfl (G.split_singleton _).compl hn
    have he : p.parent i = p.root := by
      by_contra h'
      exact (hb.top.base _ hi).outside (hsub h')
    apply hc.mono _ (hb.parts hc ha hi.1)
    intro x _
    by_cases he' : x = p.root
    · exact .inl (he'.trans he.symm)
    · exact .inr (hsub he')
  · apply hc.mono _ ht
    intro x _
    by_contra h'
    exact hn ⟨x,h'⟩

theorem Works.exists_atomic [Finite V] (h : Works p p.root (body p) f) (hc : Composes G D)
    (ht : D {p.root}) (hn : ¬D Set.univ) :
    ∃ i ∈ body p, ∃ C, Group G i (p.parent i) (child (body p) f i) C ∧
      Central G i (p.parent i) C ∧ Atomic G (rim i (p.parent i) C) ∧
      ¬D (rim i (p.parent i) C) := by
  by_contra! he
  exact hn (h.parts hc ht he)

end Rank2.Internal.Cut

