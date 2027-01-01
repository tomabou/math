import FastLDMI.Numeric.Counts

/-!
# Contracting one edge in linear time

Endpoints are redirected; only a single bit row is needed to recolor.
The cut table is shared unchanged. Every surviving edge has equal side
bits at the identified vertices, so the old rows still describe all cuts.
-/

namespace FastLDMI.Numeric.Tree

open Finset

variable {T V : Type} [DecidableEq V] (B : Tree T V)

def redirect (u v x : V) := if x = u then v else x

def contract (e u v : V) : Tree T V :=
  {B with
    verts := B.verts.erase u
    edges := B.edges.erase e
    src := fun f => redirect u v (B.src f)
    dst := fun f => redirect u v (B.dst f)
    shade := fun w => xor (B.shade w) (B.side e w)
    pos := fun i => redirect u v (B.pos i)}

structure Link (e u v : V) : Prop where
  shape : B.Shape
  edge : e ∈ B.edges
  ends : B.src e = u ∧ B.dst e = v ∨ B.src e = v ∧ B.dst e = u

variable {B} {e f u v w x y : V}

@[simp] theorem mem_contracted :
    x ∈ (B.contract e u v).verts ↔ x ≠ u ∧ x ∈ B.verts := mem_erase

@[simp] theorem mem_edges :
    f ∈ (B.contract e u v).edges ↔ f ≠ e ∧ f ∈ B.edges := mem_erase

theorem at_vertex (B : Tree T V) (e u v f : V) :
    (B.contract e u v).touches v f ↔ B.touches v f ∨ B.touches u f := by
  simp only [touches,contract,redirect]
  split_ifs <;> grind

theorem away (B : Tree T V) (e u v f : V) (hu : x ≠ u) (hv : x ≠ v) :
    (B.contract e u v).touches x f ↔ B.touches x f := by
  simp only [touches,contract,redirect]
  split_ifs <;> grind

private theorem xor_equal : ∀ a b c d : Bool,
    a ≠ b → c ≠ d → xor b d = xor a c := by decide

private theorem xor_ne : ∀ a b c : Bool, a ≠ b → xor a c ≠ xor b c := by decide

private theorem other_bit : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide

namespace Link

variable (h : B.Link e u v)
include h

omit [DecidableEq V] in
theorem rev : B.Link e v u := ⟨h.shape,h.edge,h.ends.symm⟩

omit [DecidableEq V] in
theorem first : u ∈ B.verts := by
  have a := h.shape.src_mem _ h.edge
  have b := h.shape.dst_mem _ h.edge
  rcases h.ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption

omit [DecidableEq V] in
theorem first_inc : B.touches u e := by
  rcases h.ends with ⟨a,_⟩|⟨_,b⟩
  · exact Or.inl a
  · exact Or.inr b

omit [DecidableEq V] in
theorem separates : B.split e u v := by
  have a := (h.shape.cuts _ h.edge _ h.edge).mpr rfl
  rcases h.ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a
  · exact Ne.symm a

omit [DecidableEq V] in
theorem diff : u ≠ v := fun eq => h.separates (congrArg (B.side e) eq)

omit [DecidableEq V] in
theorem colors : B.shade u ≠ B.shade v := by
  have e := h.shape.colored _ h.edge
  rcases h.ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  · exact Ne.symm e

theorem same (hf : f ∈ (B.contract e u v).edges) : B.side f u = B.side f v := by
  obtain ⟨ne,mem⟩ := mem_edges.mp hf
  have a := h.shape.other_side mem h.edge ne
  rcases h.ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a
  · exact a.symm

theorem remap (hf : f ∈ (B.contract e u v).edges) (x : V) :
    B.side f (redirect u v x) = B.side f x := by
  unfold redirect
  split
  · subst x
    exact (h.same hf).symm
  · rfl

theorem remap_color (x : V) :
    (B.contract e u v).shade (redirect u v x) = xor (B.shade x) (B.side e x) := by
  unfold redirect
  split
  · subst x
    change xor (B.shade v) (B.side e v) = _
    have a := h.colors
    have b := h.separates
    unfold split at b
    exact xor_equal _ _ _ _ a b
  · rfl

theorem remap_mem (hx : x ∈ B.verts) :
    redirect u v x ∈ (B.contract e u v).verts := by
  unfold redirect
  split
  · exact mem_contracted.mpr ⟨Ne.symm h.diff,h.rev.first⟩
  · exact mem_contracted.mpr ⟨by assumption,hx⟩

omit [DecidableEq V] in
theorem one_edge (hf : f ∈ B.edges) (a : B.touches u f) (b : B.touches v f) : f = e := by
  apply ((h.shape.cuts _ h.edge _ hf).mp _).symm
  have g := h.separates
  have k := h.diff
  unfold split at *
  unfold touches at *
  grind

/-- At the surviving vertex exactly one of the old endpoints sees the
target on its own side. The route starting there survives unchanged. -/
theorem joined_route (hy : y ∈ B.verts) (hu : u ≠ y) (hv : v ≠ y) :
    ∃! f, f ∈ (B.contract e u v).edges ∧
      (B.contract e u v).touches v f ∧ B.split f v y := by
  have gen (p q : V) (link : B.Link e p q)
      (hp : p ≠ y) (hq : q ≠ y) (inSide : B.side e p = B.side e y)
      (pair : (p = u ∧ q = v) ∨ (p = v ∧ q = u)) :
      ∃! f, f ∈ (B.contract e u v).edges ∧
        (B.contract e u v).touches v f ∧ B.split f v y := by
    have atq : B.split e q y := by
      have g := link.rev.separates
      unfold split at *
      exact fun c => g (c.trans inSide.symm)
    have unique := h.shape.route q link.rev.first y hy hq
    have only : ∀ f ∈ B.edges, B.touches q f → B.split f q y → f = e :=
      fun f hf u v => unique.unique ⟨hf,u,v⟩ ⟨h.edge,link.rev.first_inc,atq⟩
    have same (f : V) (hf : f ∈ (B.contract e u v).edges) :
        B.side f p = B.side f v ∧ B.side f q = B.side f v := by
      have := h.same hf
      grind
    have eq (f : V) :
        (f ∈ (B.contract e u v).edges ∧ (B.contract e u v).touches v f ∧ B.split f v y) ↔
        f ∈ B.edges ∧ B.touches p f ∧ B.split f p y := by
      rw [at_vertex]
      constructor
      · rintro ⟨hf,t,s⟩
        obtain ⟨sa,sb⟩ := same f hf
        obtain ⟨ne,mem⟩ := mem_edges.mp hf
        have notq : ¬B.touches q f := fun a => ne (only f mem a (by unfold split; rw [sb]; exact s))
        refine ⟨mem,?_,?_⟩
        · grind
        · unfold split at *; rwa [sa]
      · rintro ⟨hf,t,s⟩
        have ne : f ≠ e := by rintro rfl; exact s inSide
        have mem : f ∈ (B.contract e u v).edges := mem_edges.mpr ⟨ne,hf⟩
        have sa := (same f mem).1
        refine ⟨mem, by grind, ?_⟩
        unfold split at *
        rwa [← sa]
    simp_rw [eq]
    exact h.shape.route p link.first y hy hp
  by_cases e' : B.side e u = B.side e y
  · exact gen u v h hu hv e' (Or.inl ⟨rfl,rfl⟩)
  have f : B.side e v = B.side e y := by
    have g := h.separates
    exact other_bit _ _ _ g e'
  exact gen v u h.rev hv hu f (Or.inr ⟨rfl,rfl⟩)

theorem contracted : (B.contract e u v).Shape := by
  constructor
  · change (B.edges.erase e).card + 1 = (B.verts.erase u).card
    rw [card_erase_of_mem h.first,card_erase_of_mem h.edge]
    have := h.shape.size
    have := card_pos.mpr (show B.edges.Nonempty from ⟨e,h.edge⟩)
    omega
  · exact fun f hf => h.remap_mem (h.shape.src_mem _ (mem_edges.mp hf).2)
  · exact fun f hf => h.remap_mem (h.shape.dst_mem _ (mem_edges.mp hf).2)
  · exact fun i => h.remap_mem (h.shape.placed i)
  · intro f hf
    obtain ⟨ne,mem⟩ := mem_edges.mp hf
    have a := h.shape.colored f mem
    have b := h.shape.other_side h.edge mem (Ne.symm ne)
    change (B.contract e u v).shade (redirect u v (B.src f)) ≠
      (B.contract e u v).shade (redirect u v (B.dst f))
    rw [h.remap_color,h.remap_color,b]
    exact xor_ne _ _ _ a
  · intro f hf g hg
    change (B.side f (redirect u v (B.src g)) ≠ B.side f (redirect u v (B.dst g))) ↔ _
    rw [h.remap hf,h.remap hf]
    exact h.shape.cuts _ (mem_edges.mp hf).2 _ (mem_edges.mp hg).2
  · intro x hx y hy ne
    obtain ⟨xu,xm⟩ := mem_contracted.mp hx
    obtain ⟨yu,ym⟩ := mem_contracted.mp hy
    by_cases xv : x = v
    · subst x
      exact h.joined_route ym (Ne.symm yu) ne
    have f : ¬B.touches x e := by
      have := h.ends
      unfold touches
      grind
    have eq (i : V) :
        (i ∈ (B.contract e u v).edges ∧ (B.contract e u v).touches x i ∧
          (B.contract e u v).split i x y) ↔ i ∈ B.edges ∧ B.touches x i ∧ B.split i x y := by
      rw [away _ _ _ _ _ xu xv,mem_edges]
      change _ ∧ _ ∧ B.split i x y ↔ _
      grind
    simp_rw [eq]
    exact h.shape.route x xm y ym ne

end Link
end FastLDMI.Numeric.Tree
