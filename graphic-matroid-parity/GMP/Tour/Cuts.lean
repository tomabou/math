import GMP.Tour.Wiring
import GMP.Tour.Ordered
import GMP.Tour.Chords

/-!
# Recovering a fundamental cut by four strict comparisons

The parity of the two comparisons with an active edge changes exactly
at its two traversal tokens, including when we wrap at the final token.
Membership in the corresponding cut has the same changes. Their
difference is constant along the single circuit.
-/

namespace GMP.Tour

open GMP.Queries.Digit

def side (rank : ℕ → ℕ) (x y t : ℕ) :=
  ¬ ((rank x < rank t) ↔ (rank y < rank t))

instance (rank : ℕ → ℕ) (x y t : ℕ) : Decidable (side rank x y t) := by
  unfold side
  infer_instance

private theorem rotate_iff {A B C D : Prop} (h : (A ↔ B) ↔ (C ↔ D)) :
    (A ↔ C) ↔ (B ↔ D) := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> simp_all

def coord (rank : ℕ → ℕ) (x y u v : ℕ) : Bit :=
  (cmp false (rank x) (rank u) + cmp false (rank y) (rank u)) +
  (cmp false (rank x) (rank v) + cmp false (rank y) (rank v))

variable {V L x y u v marker : ℕ} {rank home mate rot next : ℕ → ℕ} {S : ℕ → Prop}

theorem side_bit (rank : ℕ → ℕ) (x y t : ℕ) :
    cmp false (rank x) (rank t) + cmp false (rank y) (rank t) =
    (if side rank x y t then 1 else 0) := by
  by_cases a : rank x < rank t <;> by_cases b : rank y < rank t <;>
    simp [cmp,side,a,b,CharTwo.add_self_eq_zero]

theorem coord_nonzero :
    coord rank x y u v ≠ 0 ↔ ¬ (side rank x y u ↔ side rank x y v) := by
  rw [coord,side_bit,side_bit]
  by_cases a : side rank x y u <;> by_cases b : side rank x y v <;>
    simp [a,b,CharTwo.add_self_eq_zero]

theorem Ordered.boundary (o : Ordered L marker next rank) (hx : x < L)
    (hy : y < L) (ne : x ≠ y) (t : ℕ) (ht : t < L) :
    (¬ (side rank x y t ↔ side rank x y (next t))) ↔ t = x ∨ t = y := by
  have ux : t = x ↔ rank t = rank x := ⟨congrArg rank,o.inj _ ht _ hx⟩
  have uy : t = y ↔ rank t = rank y := ⟨congrArg rank,o.inj _ ht _ hy⟩
  have diff := mt (o.inj _ hx _ hy) ne
  rw [ux,uy,side,side]
  by_cases last : t = marker
  · rw [last,o.first]
    have p := o.last
    have a := o.bound hx
    have b := o.bound hy
    omega
  rw [o.step ht last]
  omega

theorem Cycle.constant (h : Cycle L next) (P : ℕ → Prop)
    (same : ∀ t < L, P t ↔ P (next t)) (hu : u < L) (hv : v < L) : P u ↔ P v :=
  ⟨fun yes => h.all P ⟨u,hu,yes⟩ (fun t ht => (same t ht).mp) v hv,
   fun yes => h.all P ⟨v,hv,yes⟩ (fun t ht => (same t ht).mp) u hu⟩

theorem Wiring.same_cut (w : Wiring V L home mate) (r : Rotation V L home rot)
    (o : Ordered L marker (rot ∘ mate) rank) (hx : x < L) (ne : mate x ≠ x)
    (sep : Separating L home mate x S) (hu : u < L) (hv : v < L) :
    (side rank x (mate x) u ↔ side rank x (mate x) v) ↔ (S (home u) ↔ S (home v)) := by
  let P := fun t => side rank x (mate x) t ↔ S (home t)
  have same : ∀ t < L, P t ↔ P ((rot ∘ mate) t) := by
    intro t ht
    have d := (o.boundary hx (w.bound x hx) ne.symm t ht).trans (sep t ht).symm
    unfold P
    rw [Function.comp_apply,r.stays _ (w.bound t ht)]
    simp only [Function.comp_apply] at d
    exact rotate_iff (by simpa only [not_iff_not] using d)
  have const := o.cycle.constant P same hu hv
  unfold P at const
  exact rotate_iff const

theorem Wiring.coordinate (w : Wiring V L home mate) (r : Rotation V L home rot)
    (o : Ordered L marker (rot ∘ mate) rank) (hx : x < L) (ne : mate x ≠ x)
    (sep : Separating L home mate x S) (hu : u < L) (hv : v < L) :
    coord rank x (mate x) u v ≠ 0 ↔ ¬ (S (home u) ↔ S (home v)) :=
  coord_nonzero.trans (not_congr (w.same_cut r o hx ne sep hu hv))

def ends (rank mate : ℕ → ℕ) (x : ℕ) : Chord :=
  (min (rank x) (rank (mate x)),max (rank x) (rank (mate x)))

theorem Wiring.no_alternation (w : Wiring V L home mate) (r : Rotation V L home rot)
    (o : Ordered L marker (rot ∘ mate) rank) (hx : x < L) (hy : y < L) :
    ¬ Crossing (ends rank mate x) (ends rank mate y) := by
  intro cross
  unfold Crossing ends at cross
  simp only at cross
  have ne : mate x ≠ x := by rintro eq; rw [eq] at cross; omega
  obtain ⟨S,sep⟩ := w.separate x hx ne
  have other : ¬ (y = x ∨ y = mate x) := by
    rintro (eq|eq)
    · rw [eq] at cross
      omega
    rw [eq,w.involution x hx] at cross
    omega
  have same := (w.same_cut r o hx ne sep hy (w.bound _ hy)).mpr
    (not_not.mp (mt (sep y hy).mp other))
  unfold side at same
  omega

theorem Wiring.nested (w : Wiring V L home mate) (r : Rotation V L home rot)
    (o : Ordered L marker (rot ∘ mate) rank) (s : Finset ℕ)
    (within : ∀ i ∈ s, i < L) : Nested (s.image (ends rank mate)) := by
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  exact w.no_alternation r o (within _ hx) (within _ hy)

end GMP.Tour
