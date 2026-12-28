import GMP.Panels.Square

/-!
# The first passing unit is sufficient

In the ordered list of permitted copies the actual strand of a
candidate differs from its original strand only by earlier original
strands. The zero copy comes first to account for the common link.
A virtual winner guarantees the existence of a successful trial.
-/

namespace GMP.Panels.Commit

open GMP.Cost UMP.Root Finset

variable {R X : Type} {n : ℕ} {A : Table R R} {N : Names n R}
  {w : Face R} {x y a b : R} {d : ℕ}

theorem Face.row : Face.value A (d,true,y,a,b) x ≠ 0 ↔ Cross (A a) (A b) x y := by
  simp [Face.value,strand,Cross,sub_ne_zero,mul_comm]

theorem Face.column : Face.value A (d,false,y,a,b) x ≠ 0 ↔ Cross (A x) (A y) a b := by
  simp [Face.value,strand,Cross,sub_ne_zero]

/-- The order is part of the statement. -/
structure Triangular (A : Table R R) (N : Names n R) (row : Bool)
    (i : Fin n) (xs : List (Fin n)) (T : Fin n → R → Bit) : Prop where
  member : i ∈ xs
  fixed : ∀ j ∈ xs, strand A (!row) (N.actual j) = strand A (!row) (N.unit i)
  earlier : ∀ p j t, xs = p ++ j::t → ∃ k : Fin n → Bit, ∀ r,
    strand A row (N.actual j) r = T j r +
      ∑ a ∈ p.toFinset, k a * T a r
  seed : ∀ w : Face R, w.2.1 = row → Face.value A w (N.unit i) ≠ 0 →
    ∃ j ∈ xs, Face.trial A w (T j) ≠ 0

def First (P : X → Prop) (xs : List X) (j : X) : Prop :=
  P j ∧ ∃ p t, xs = p ++ j::t ∧ ∀ i ∈ p, ¬ P i

theorem First.mem {P : X → Prop} {xs : List X} {j : X} (h : First P xs j) : j ∈ xs := by
  obtain ⟨_,p,t,rfl,_⟩ := h
  simp

theorem First.head {P : X → Prop} {j : X} (xs : List X) (h : P j) : First P (j::xs) j :=
  ⟨h,[],xs,rfl,by simp⟩

theorem First.skip {P : X → Prop} {xs : List X} {i j : X} (h : First P xs j) (bad : ¬ P i) :
    First P (i::xs) j := by
  obtain ⟨pass,p,t,rfl,earlier⟩ := h
  exact ⟨pass,i::p,t,rfl,by simpa only [List.forall_mem_cons] using And.intro bad earlier⟩

variable {i j : Fin n} {xs : List (Fin n)} {T : Fin n → R → Bit}

theorem Triangular.value (h : Triangular A N w.2.1 i xs T)
    (first : First (fun z => Face.trial A w (T z) ≠ 0) xs j) :
    Face.value A w (N.actual j) = Face.trial A w (T j) := by
  obtain ⟨_,p,t,cut,bad⟩ := first
  obtain ⟨k,eq⟩ := h.earlier p j t cut
  let c := strand A w.2.1
  let y := w.2.2.1
  let a := w.2.2.2.1
  let b := w.2.2.2.2
  have zero : (∑ z ∈ p.toFinset, k z * T z a) * c y b =
      (∑ z ∈ p.toFinset, k z * T z b) * c y a := by
    rw [sum_mul,sum_mul]
    refine sum_congr rfl ?_
    intro z hz
    have e : T z a * c y b = T z b * c y a :=
      sub_eq_zero.mp (Classical.byContradiction (bad z (List.mem_toFinset.mp hz)))
    rw [mul_assoc,e,mul_assoc]
  change c (N.actual j) a * c y b - c (N.actual j) b * c y a =
    T j a * c y b - T j b * c y a
  have l : c (N.actual j) a = _ := eq a
  have r : c (N.actual j) b = _ := eq b
  rw [l,r,add_mul,add_mul]
  unfold c at zero ⊢
  rw [zero,add_sub_add_right_eq_sub]

theorem Triangular.passes (h : Triangular A N w.2.1 i xs T)
    (first : First (fun z => Face.trial A w (T z) ≠ 0) xs j) :
    Face.value A w (N.actual j) ≠ 0 := by
  rw [h.value first]
  exact first.1

end GMP.Panels.Commit
