import Rank2.Internal.ResidualGraph

/-! Each non-root label with a non-root owner contributes one leaf
with two extra markers. The sum of all leaf lengths is at most
three times the input size. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {V A : Type} [Monoid A] {G : Web V A}
    {p : Priority G} {C S T R : Set V} {f l : V → V} {i j x y : V} {D : Set V → Prop}

def selected (o : V) (f l : V → V) (x : V) := l x = x ∧ x ≠ o ∧ f x ≠ o

def leaf (par f l : V → V) (x : V) := rim (f x) (par (f x)) {y | l y = x}

structure Leaves (p : Priority G) (f l : V → V) : Prop where
  cert : Works p p.root (body p) f
  classes : Scc.Labels (graph p f) l

namespace Leaves

theorem group (h : Leaves p f l) (hx : selected p.root f l x) :
    Group G (f x) (p.parent (f x)) (child (body p) f (f x)) {y | l y = x} := by
  have hf := (h.classes x).1
  rw [hx.1] at hf
  have hm : x ∈ child (body p) f (f x) := ⟨hx.2.1,rfl⟩
  exact graph.group (hf.tight.restrict (graph.closed p f _) hx.1 hm) ⟨x,hx.1⟩ hf

theorem central [Finite V] (h : Leaves p f l) (hx : selected p.root f l x) :
    Central G (f x) (p.parent (f x)) {y | l y = x} := by
  obtain ⟨B,hb⟩ := h.cert
  exact (hb.shell _ hx.2.2).central.group (h.group hx)

theorem atomic [Finite V] (h : Leaves p f l) (hx : selected p.root f l x) :
    Atomic G (leaf p.parent f l x) ∧ Linked G (leaf p.parent f l x) :=
  ⟨(h.central hx).atomic (h.group hx).fixed,(h.central hx).linked⟩

theorem classify (h : Leaves p f l) (hi : i ∈ body p)
    (hg : Group G i (p.parent i) (child (body p) f i) C) :
    ∃ x, selected p.root f l x ∧ leaf p.parent f l x = rim i (p.parent i) C := by
  obtain ⟨y,hy⟩ := hg.ne
  have he : C = {z | l z = l y} := (graph.full hg).unique (h.classes y).1 hy rfl
  have hm : l y ∈ C := he.symm ▸ (show l y ∈ {z | l z = l y} from (h.classes y).2)
  have hf := hg.sub hm
  refine ⟨l y,⟨(h.classes y).2,hf.1,fun h' => hi (hf.2.symm.trans h')⟩,?_⟩
  rw [leaf,hf.2,he]

theorem iff [Finite V] (h : Leaves p f l) (hc : Composes G D) (ht : D {p.root}) :
    D Set.univ ↔ ∀ x, selected p.root f l x → D (leaf p.parent f l x) := by
  refine ⟨fun hh _ _ => hc.mono (Set.subset_univ _) hh,?_⟩
  intro ha
  apply h.cert.parts hc ht
  intro i hi C hg _ _
  obtain ⟨x,hx,he⟩ := h.classify hi hg
  rw [← he]
  exact ha x hx

end Leaves

theorem leaf_size [Finite V] (par f l : V → V) (x : V) :
    (leaf par f l x).ncard ≤ {y | l y = x}.ncard + 2 := by
  have h₁ := Set.ncard_insert_le (f x) {y | l y = x}
  have h₂ := Set.ncard_insert_le (par (f x)) (insert (f x) {y | l y = x})
  unfold leaf rim
  omega

theorem total_leaf_size {m : ℕ} (par f l : Fin m → Fin m) :
    ∑ x, (leaf par f l x).ncard ≤ 3*m := by
  have h (x : Fin m) : {y | l y = x}.ncard =
      ∑ y : Fin m, if l y = x then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    let s := Finset.univ.filter (fun y => l y = x)
    have he : {y | l y = x} = (s : Set (Fin m)) := by ext; simp [s]
    rw [he,Set.ncard_coe_finset,Finset.sum_const]; simp [s]
  calc
    _ ≤ ∑ x, ({y | l y = x}.ncard+2) := Finset.sum_le_sum (fun x _ => leaf_size par f l x)
    _ = 3*m := by
      rw [Finset.sum_add_distrib]
      simp_rw [h]
      rw [Finset.sum_comm]
      simp
      omega

end Rank2.Internal.Cut

