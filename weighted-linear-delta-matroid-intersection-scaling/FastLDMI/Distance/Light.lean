import FastLDMI.Distance.Clip

/-! # Counting all the axes that any chosen location can meet -/
open Finset LDMI
open scoped Classical
namespace FastLDMI.Distance
open Numeric Arbor
noncomputable section
variable {T V W : Type} [DecidableEq W] {B : Tree T W}
  {x y : W} {t : Finset T} {d : W → ℕ} {D : MatrixD V W} {P : Finset W}

def Near (B : Tree T W) (d : W → ℕ) (v : W) :=
  ∀ e ∈ B.incident v, d v < 2*B.len e

theorem Near.link (s : B.Shape) (l : Label (twice B) d)
    (i : x ∈ B.verts) (j : y ∈ B.verts) (a : Near B d x) (b : Near B d y) (n : x ≠ y) :
    ∃ e ∈ B.edges, B.touches x e ∧ B.touches y e := by
  obtain ⟨e,⟨u,v,w⟩,_⟩ := s.route _ i _ j n
  obtain ⟨f,⟨g,h,k⟩,_⟩ := s.route _ j _ i n.symm
  by_cases m : f = e
  · subst f; exact ⟨e,u,v,h⟩
  have p := a _ ((B.mem_incident _ _).mpr ⟨u,v⟩)
  have q := b _ ((B.mem_incident _ _).mpr ⟨g,h⟩)
  have r := l.lower (v := x) i (w := y) j
  rw [twice_metric,Tree.metric,← sum_erase_add _ _ u,
    ← sum_erase_add _ _ (mem_erase.mpr ⟨m,g⟩ : f ∈ B.edges.erase e),if_pos w,
    if_pos (show B.split f x y from Ne.symm k)] at r
  omega

theorem Near.color (s : B.Shape) (l : Label (twice B) d)
    (i : x ∈ B.verts) (j : y ∈ B.verts) (a : Near B d x) (b : Near B d y)
    (eq : B.shade x = B.shade y) : x = y := by
  by_contra n
  obtain ⟨e,h,r,v⟩ := a.link s l i j b n
  have := s.colored _ h
  unfold Tree.touches at *
  grind

theorem Near.unique (s : B.Shape) (l : Label (twice B) d)
    (sub : P ⊆ B.verts) (w : B.Independent P) (i : x ∈ P) (j : y ∈ P)
    (a : Near B d x) (b : Near B d y) : x = y := by
  by_contra n
  obtain ⟨e,h,r,v⟩ := a.link s l (sub i) (sub j) b n
  have := w e h
  unfold Tree.touches at *
  grind

theorem Near.count (s : B.Shape) (l : Label (twice B) d) (sub : P ⊆ B.verts) :
    (P.filter (Near B d)).card ≤ 2 := by
  have h : Set.InjOn B.shade ↑(P.filter (Near B d)) := by
    intro x i y j z
    obtain ⟨u,p⟩ := mem_filter.mp i
    obtain ⟨v,q⟩ := mem_filter.mp j
    exact p.color s l (sub u) (sub v) q z
  rw [← card_image_of_injOn h]
  exact (card_le_univ _).trans (by decide)

variable [Fintype V]

def reach (B : Tree T W) (D : MatrixD V W) (v : W) :=
  univ.filter fun i => Near B (D i) v
def size (B : Tree T W) (D : MatrixD V W) (v : W) := (reach B D v).card

theorem size_sum (s : B.Shape) (l : ∀ i, Label (twice B) (D i)) (sub : P ⊆ B.verts) :
    ∑ v ∈ P, size B D v ≤ 2*Fintype.card V := by
  have e : ∑ v ∈ P, size B D v = ∑ i, (P.filter (Near B (D i))).card := by
    have q {A : Type} (s : Finset A) (p : A → Prop) [DecidablePred p] :
        (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by rw [← sum_filter]; simp
    simp only [size,reach,q]
    rw [sum_comm]
  rw [e]
  have p := sum_le_sum (s := (univ : Finset V)) (fun i _ => Near.count s (l i) sub)
  simpa [Nat.mul_comm] using p

theorem reach_disjoint (s : B.Shape) (l : ∀ i, Label (twice B) (D i)) (sub : P ⊆ B.verts)
    (w : B.Independent P) (i : x ∈ P) (j : y ∈ P) (n : x ≠ y) :
    Disjoint (reach B D x) (reach B D y) := by
  rw [disjoint_left]
  exact fun k a b => n (Near.unique s (l k) sub w i j (mem_filter.mp a).2 (mem_filter.mp b).2)

theorem light (s : B.Shape) (l : ∀ i, Label (twice B) (D i))
    {M : ℕ} (big : 128*M < t.card) (room : Fintype.card V ≤ M^2) :
    B.Light t M (size B D) := by
  refine Or.inr ⟨big,(size_sum s l ?_).trans (Nat.mul_le_mul_left _ room)⟩
  exact fun v a => (mem_filter.mp (mem_filter.mp a).1).1

end
end FastLDMI.Distance
