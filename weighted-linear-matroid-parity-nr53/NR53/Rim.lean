import NR53.Pile

/-! A local description of the children that will be exposed
when a previously positive branch reaches length zero. All
constraints are restricted to the parent, including the pointers. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {P Q : FamilyOut F (Fin n)} {a t : ℕ}

section

structure Plate (F : Type) [Field F] (n : ℕ) where
  pin : Fin n → Fin n
  scalar : Fin n → F
  K : Matrix (Fin n) (Fin n) F
  alt : Alt K
  old : Fin n → Pile F
  price : Fin n → ℤ
  parts : Fin n → FamilyOut F (Fin n)

namespace Plate
variable {d : Plate F n}

def cell (d : Plate F n) (j : Fin n) := {i | d.pin i = j}

def lift (d : Plate F n) (j : Fin n) : (Fin n → F) →ₗ[F] (Fin n → F) :=
  Matrix.toLin' (Matrix.of fun i l => (axis F l + d.scalar l • axis F j) i)

theorem axis_at (d : Plate F n) (j i : Fin n) :
    d.lift j (axis F i) = axis F i + d.scalar i • axis F j := by
  ext k
  rw [lift,Matrix.toLin'_apply]
  exact dot_axis _ _

def expose (d : Plate F n) (j : Fin n) (x : Ext F (Fin n → F)) :=
  Wedge.push (d.lift j) ((matrixForm d.alt).C x)

structure Points (d : Plate F n) (h : Fin n → Pile F) (L : Set (Fin n)) : Prop where
  exists_at : ∀ i ∈ L, 0 < (h i).2.1
  from_old : ∀ i ∈ L, Pile.Same (d.old i) (Pile.pop (h i))
  head : ∀ i ∈ L, (Pile.top (h i)).2.1 = (d.pin i).val
  coeff : ∀ i ∈ L, (Pile.top (h i)).2.2.1 = d.scalar i
  entry : ∀ i ∈ L, ∀ k ∈ L, edge (Pile.top (h i)).2.2.2 i.val k.val = d.K i k

structure Inside (d : Plate F n) (s : Fin n → ℤ) (j : Fin n) (L : Set (Fin n))
    (P : FamilyOut F (Fin n)) : Prop where
  child : ∀ i ∈ L, d.pin i ∈ centers d.pin L
  subset : ∀ k ∈ centers d.pin L, d.cell k ⊆ L
  pinned : d.scalar j = 0
  price : ∀ i ∈ L, d.scalar i ≠ 0 → d.price j ≤ d.price i ∧ s j = s i
  distinct : ∀ i ∈ L, ∀ k ∈ L, d.pin i = d.pin k → d.K i k = 0
  legal : ∀ i ∈ L, ∀ k ∈ L, d.K i k ≠ 0 → 0 ≤ d.price i + d.price k ∧ s i + s k = 0
  raw : Related (Join d.parts (centers d.pin L)) P (d.expose j)

theorem Points.change (m : Points d h L)
    (e : ∀ i ∈ L, (h i).2 = (h' i).2 ∨ Pile.Same (h i) (h' i)) : Points d h' L := by
  have u (i) (v : i ∈ L) : Pile.Same (h i) (Pile.resize (h' i) (h i).1) := by
    rcases e i v with a|a
    · exact ⟨rfl,by rw [Pile.resize,a],fun _ _ => by rw [Pile.resize,a]⟩
    · exact ⟨rfl,a.height,a.cells⟩
  have q (i) (v : i ∈ L) : Pile.top (h i) = Pile.top (h' i) :=
    (u i v).last (m.exists_at _ v)
  exact ⟨fun i v => lt_of_lt_of_eq (m.exists_at _ v) (u i v).height,
    fun i v => (m.from_old i v).trans ((u i v).prev (m.exists_at _ v)),
    fun i v => by rw [← q i v,m.head _ v],fun i v => by rw [← q i v,m.coeff _ v],
    fun i v k w => by rw [← q i v,m.entry i v k w]⟩

end Plate

end

/-! A suspended computation may be shortened to any positive
length. Its real output family and its child pointers stay fixed. -/
section

theorem real_at (v : Realizes p s P (stars F j L)) (m : Located P L) (u : j ∈ L)
    (e : ∀ i ∈ L, p i = r i) : Realizes r s P (stars F j L) := by
  refine ⟨v.empty,?_,v.span⟩
  intro w b x y z
  obtain ⟨q,l⟩ := v.bound z
  refine ⟨q.localize (m z) ?_ e,l⟩
  apply OnAxes.in_span _ (fun _ => on_star u)
  rw [← v.span]
  exact Submodule.subset_span ⟨_,_,_,z⟩

inductive Shelf (s : Fin n → ℤ) : (Fin n → ℤ) → (Fin n → Pile F) →
    Fin n → Set (Fin n) → FamilyOut F (Fin n) → Prop
  | flat {p : Fin n → ℤ} {h : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
      {P : FamilyOut F (Fin n)} (held : j ∈ L) (other : ∃ i ∈ L, i ≠ j)
      (empty : ∀ i ∈ L, (h i).1 = 0) (val : P = leaf F p s j L) :
      Shelf s p h j L P
  | high {p : Fin n → ℤ} {h : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
      {P : FamilyOut F (Fin n)} {d : Plate F n} {a : ℕ}
      (held : j ∈ L) (other : ∃ i ∈ L, i ≠ j)
      (pos : 0 < a) (len : ∀ i ∈ L, (h i).1 = a)
      (same : ∀ i ∈ L, p i = stretch d.price j (a:ℤ) i)
      (points : d.Points h L) (info : d.Inside s j L P)
      (lower : ∀ k ∈ centers d.pin L, Shelf s d.price d.old k (d.cell k) (d.parts k))
      (place : Located P L)
      (valid : ∀ u : ℕ, 0 < u → Realizes (stretch d.price j (u:ℤ)) s P (stars F j L)) :
      Shelf s p h j L P

namespace Shelf
variable (m : Shelf s p h j L P)
include m

theorem held : j ∈ L := by cases m <;> assumption
theorem other : ∃ i ∈ L, i ≠ j := by cases m <;> assumption

theorem size (i) (e : i ∈ L) : (h i).1 = (h j).1 := by
  cases m with
  | flat v _ y => rw [y i e,y j v]
  | high v _ _ y => rw [y i e,y j v]

theorem place : Located P L := by
  cases m with
  | flat v _ _ z => rw [z]; exact leaf_place v
  | high => assumption

theorem real (o : ∀ i, s i % 2 = 1) : Realizes p s P (stars F j L) := by
  cases m with
  | flat _ _ _ z => rw [z]; exact leaf_exposed o
  | high v _ l _ e _ _ _ w u => exact real_at (u _ l) w v (fun i b => (e i b).symm)

theorem move (e : ∀ i ∈ L, p i = r i) (y : ∀ i ∈ L, Pile.Same (h i) (h' i)) :
    Shelf s r h' j L P := by
  cases m with
  | flat v u a z =>
    exact .flat v u (fun i b => (y _ b).len.symm.trans (a _ b))
      (z.trans (leaf_eq (fun i b _ => by rw [e i b,e j v])))
  | high v u g a d w i l x t =>
    exact .high v u g (fun i b => (y _ b).len.symm.trans (a _ b))
      (fun i b => (e i b).symm.trans (d _ b)) (w.change (fun i b => .inr (y _ b))) i l x t

end Shelf

end

/-! Intermediate state after moving and before popping. A branch
that reaches zero is still readable with its old pointers. -/
structure Unseals (s p : Fin n → ℤ) (h : Fin n → Pile F)
    (j : Fin n) (L : Set (Fin n)) (P : FamilyOut F (Fin n)) (d : Plate F n) : Prop where
  held : j ∈ L
  points : d.Points h L
  info : d.Inside s j L P
  price : ∀ i ∈ L, p i = d.price i
  lower : ∀ k ∈ centers d.pin L, Shelf s d.price d.old k (d.cell k) (d.parts k)
  real : Realizes (stretch p j 1) s P (stars F j L)

def Rim (s p : Fin n → ℤ) (h : Fin n → Pile F)
    (j : Fin n) (L : Set (Fin n)) (P : FamilyOut F (Fin n)) (openNow : Prop) :=
  (openNow → ∃ d, Unseals s p h j L P d) ∧ (¬openNow → Shelf s p h j L P)

def endsAt (h : Pile F) (t : ℕ) := 0 < h.1 ∧ h.1 = t

theorem Shelf.shorten (m : Shelf s p h j L P) (limit : 0 < (h j).1 → t ≤ (h j).1)
    (e : ∀ i ∈ L, r i = stretch p j (-(t:ℤ)) i)
    (y : ∀ i ∈ L, h' i = Pile.resize (h i) ((h i).1 - t)) :
    Rim s r h' j L P (endsAt (h j) t) := by
  cases m with
  | flat v u z q =>
    refine ⟨fun a => False.elim (by have := z j v; unfold endsAt at a; omega),?_⟩
    intro _
    refine .flat v u (fun i w => by rw [y i w,Pile.resize,z i w];simp) (q.trans ?_)
    apply leaf_eq
    intro i w n
    rw [e i w,e _ v,stretch,stretch,ite_eq_right (Ne.symm n),ite_eq_left rfl]
    omega
  | @high _ _ _ _ _ d a v u l z q m f w x k =>
    have hle : t ≤ a := by rw [z j v] at limit; exact limit l
    have fixed := m.change (h' := h') (fun i b => Or.inl (by rw [y i b]; rfl))
    have vals (i) (b : i ∈ L) : r i = stretch d.price j ((a-t:ℕ):ℤ) i := by
      rw [e _ b,stretch,q i b,stretch,stretch]
      split <;> omega
    unfold endsAt
    rw [z j v]
    constructor
    · rintro ⟨_,rfl⟩
      have l' (i) (b : i ∈ L) : r i = d.price i := by
        simpa [stretch] using vals _ b
      refine ⟨d,v,fixed,f,l',w,real_at (k 1 (by decide)) x v ?_⟩
      intro i b
      simp [stretch,l' i b]
    · intro r'
      exact .high v u (show 0 < a-t by omega)
        (fun i b => by rw [y i b,Pile.resize,z i b]) vals fixed f w x k

end NR53.Front
