import Rank2.Internal.Grow

/-! Certificates for assembling the recursive refinement. Only the
owner vector is needed by the subsequent computation. All of the
sets B used in the correctness proof can remain existential. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {V A : Type} [Monoid A] {G : Web V A}
    {p : Priority G} {P Q R S T U : Set V} {B : V → Set V} {r t x y i j o : V}
    {f f' : V → V}

def child (P : Set V) (f : V → V) (i : V) : Set V := {x ∈ P | f x = i}

structure Section (p : Priority G) (o : V) (P : Set V) (f : V → V) (B : V → Set V) : Prop where
  outside : o ∉ P
  bound : ∀ x ∈ P, f x ∈ insert o P
  top : Layer p P (child P f o) B
  sub : ∀ x ∈ P, B x ⊆ P
  shell : ∀ x ∈ P, Shell p x (p.parent x) (B x) (child P f x) B

def Works (p : Priority G) (o : V) (P : Set V) (f : V → V) := ∃ B, Section p o P f B

namespace Section

theorem congr (h : Section p o P f B) {B' : V → Set V}
    (hf : ∀ x ∈ P, f' x = f x) (hb : ∀ x ∈ P, B' x = B x) : Section p o P f' B' := by
  have he (i) : child P f' i = child P f i := by
    ext x
    simp only [child,Set.mem_ofPred_eq]
    exact and_congr_right (fun hx => by rw [hf _ hx])
  refine ⟨h.outside,fun x hx => by rw [hf _ hx]; exact h.bound _ hx,?_,
    fun x hx => by rw [hb _ hx]; exact h.sub _ hx,?_⟩
  · rw [he]
    exact h.top.congr (fun x hx => hb _ hx.1)
  · intro x hx
    rw [hb _ hx,he]
    have hh := h.shell _ hx
    exact ⟨hh.base,hh.split,hh.layer.congr (fun y hy => hb _ hy.1)⟩

theorem no (h : Section p o P f B) (hx : x ∈ P) (hy : y ∉ P) (ho : y ≠ o) : f x ≠ y := by
  rintro rfl
  exact (h.bound _ hx).elim ho hy

theorem join (h : Section p o P f B) (k : Section p o Q f B)
    (hd : Disjoint P Q) (hc : ∀ U ⊆ P ∪ Q, G.Split U → U ⊆ P ∨ U ⊆ Q) :
    Section p o (P ∪ Q) f B := by
  refine ⟨fun ho => ho.elim h.outside k.outside,?_,?_,?_,?_⟩
  · rintro x (hx|hx)
    · exact Set.insert_subset_insert Set.subset_union_left (h.bound _ hx)
    · exact Set.insert_subset_insert Set.subset_union_right (k.bound _ hx)
  · have he : child (P ∪ Q) f o = child P f o ∪ child Q f o := by
      ext x
      simp only [child,Set.mem_ofPred_eq,Set.mem_union]
      tauto
    rw [he]
    exact h.top.join k.top hd hc
  · rintro x (hx|hx)
    · exact (h.sub _ hx).trans Set.subset_union_left
    · exact (k.sub _ hx).trans Set.subset_union_right
  · rintro x (hx|hx)
    · have he : child (P ∪ Q) f x = child P f x := by
        refine Set.Subset.antisymm ?_ (fun y hy => ⟨.inl hy.1,hy.2⟩)
        intro y hy
        refine ⟨hy.1.resolve_right (fun hh => k.no hh (Set.disjoint_left.mp hd hx)
          (fun e => h.outside (e ▸ hx)) hy.2),hy.2⟩
      rw [he]
      exact h.shell _ hx
    · have he : child (P ∪ Q) f x = child Q f x := by
        refine Set.Subset.antisymm ?_ (fun y hy => ⟨.inr hy.1,hy.2⟩)
        intro y hy
        refine ⟨hy.1.resolve_left (fun hh => h.no hh (Set.disjoint_left.mp hd.symm hx)
          (fun e => k.outside (e ▸ hx)) hy.2),hy.2⟩
      rw [he]
      exact k.shell _ hx

theorem add (h : Section p i (P \ {i}) f B)
    (hp : p.Base i j P) (hs : G.Split P) (ho : o ∉ P)
    (hf : f i = o) (hb : B i = P) : Section p o P f B := by
  have hmem {x} (hx : x ∈ P) (hne : x ≠ i) : x ∈ P \ {i} := ⟨hx,hne⟩
  have he : child P f o = {i} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨hp.mem,hf⟩)
    intro x hx
    by_contra hn
    have hx' := h.bound _ (hmem hx.1 hn)
    rw [hx.2] at hx'
    exact ho (hx'.elim (fun h' => h'.symm ▸ hp.mem) (fun h' => h'.1))
  have he' (x) (hx : x ∈ P) : child P f x = child (P \ {i}) f x := by
    refine Set.Subset.antisymm ?_ fun _ hy => ⟨hy.1.1,hy.2⟩
    intro y hy
    refine ⟨hmem hy.1 ?_,hy.2⟩
    rintro rfl
    exact ho (hf ▸ hy.2.symm ▸ hx)
  refine ⟨ho,?_,?_,?_,?_⟩
  · intro x hx
    by_cases he : x = i
    · subst x; exact .inl hf
    · exact .inr ((h.bound _ (hmem hx he)).elim (fun h' => h'.symm ▸ hp.mem)
        (fun h' => h'.1))
  · rw [he]
    exact Layer.singleton hp hs hb
  · intro x hx
    by_cases he : x = i
    · subst x; rw [hb]
    · exact (h.sub _ (hmem hx he)).trans Set.sdiff_subset
  · intro x hx
    rw [he' x hx]
    by_cases he : x = i
    · subst x; rw [hb,hp.exit]; exact ⟨hp,hs,h.top⟩
    · exact h.shell _ (hmem hx he)

end Section
end Rank2.Internal.Cut

