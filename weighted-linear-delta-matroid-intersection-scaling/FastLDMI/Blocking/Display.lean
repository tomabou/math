import FastLDMI.Blocking.B10
import LDMI.Reindex

/-!
A common interpretation of the root table. It is enough to identify
the positions of each block, check their entries and verify zero
contact between different blocks. The resulting regularity equivalence
holds for all selections, not just for committed paths.
-/

namespace FastLDMI.Blocking.Root
open LDMI Finset

variable {K V : Type} [Field K] [DecidableEq V] {m n : ℕ} {s : Shape n}
  {A : Mat V K}

/-- A sequence of rectangular blocks in the physical alternating matrix.
The last row positions have yet to be placed, since they belong to the
next block or to the centre. -/
inductive Strips (A : Mat V K) :
    {n : ℕ} → (s : Shape n) → Web K s → (s.Slice → Finset V) → Prop where
  | base {n : ℕ} (l : Flags n) (all : ∀ i, l i) : Strips A (.base n) l (fun _ => ∅)
  | link {m n : ℕ} {s : Shape m} {w : Web K s} {P : s.Slice → Finset V}
      (prev : Strips A s w P)
      (B : Fin m → Fin n → K) (f : Fin m ⊕ Fin n → V) (inj : Function.Injective f)
      (copy : ∀ i j, A (f i) (f j) = rect B i j)
      (apart : ∀ x, ∀ i ∈ P x, ∀ j, A i (f j) = 0) :
      Strips A (s.step n) (w,B) (fun x => P x.1 ∪ ((s.top x.1).disjSum x.2).image f)

variable [Fintype V]

theorem Strips.regular {w : Web K s} {P : s.Slice → Finset V}
    (e : Strips A s w P) (alt : Alt A) (x : s.Slice) : Reg A (P x) ↔ s.Fits K w x := by
  induction e with
  | base l all => exact iff_of_true (reg_empty _) (fun i _ => all i)
  | link prev B f inj copy apart ih =>
    rw [Shape.Fits,reg_blocks alt]
    · exact and_congr (ih x.1) (reg_image inj fun i _ j _ => (copy i j).symm)
    · intro i hi j hj
      obtain ⟨u,_,rfl⟩ := mem_image.mp hj
      exact apart _ _ hi u

theorem even_display {w : Web K s} {P : s.Slice → Finset V}
    (e : Strips A s w P) (alt : Alt A) (Q : Mat (Fin n) K)
    (f : Fin n → V) (inj : Function.Injective f)
    (copy : ∀ i j, A (f i) (f j) = Q i j)
    (apart : ∀ x, ∀ i ∈ P x, ∀ j, A i (f j) = 0) (x : s.Slice) :
    s.Feasible K (w,Q) x ↔ Reg A (P x ∪ (s.top x).image f) := by
  rw [Shape.Feasible,reg_blocks alt]
  · exact and_congr (e.regular alt x).symm
      (reg_image inj (fun i _ j _ => (copy i j).symm)).symm
  · intro i hi j hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj
    exact apart _ _ hi u

/-- The odd case uses a matching centre. Its test is exactly that the
last subset is a union of the fixed pairs. -/
theorem matching_reg {Q : Mat (Fin n) K} {mate : Fin n → Fin n}
    (sk : Skew Q) (edges : ∀ i j, Q i j ≠ 0 ↔ j = mate i) (S : Finset (Fin n)) :
    Reg Q S ↔ ∀ i ∈ S, mate i ∈ S := by
  constructor
  · intro h i hi
    obtain ⟨j,hj,nz⟩ := h.row sk.alt hi
    exact (edges i j).mp nz ▸ hj
  · intro closed v hv i
    by_cases hi : i ∈ S
    · have m := closed i hi
      have z := hv.2 _ m
      have nz := (edges i _).mpr rfl
      rw [mv_sum _ hv.1,sum_eq_single_of_mem i hi] at z
      · exact (mul_eq_zero.mp z).resolve_left (sk.alt.flip nz)
      · intro j _ ne
        have no : Q (mate i) j = 0 := not_ne_iff.mp fun h =>
          ne (((edges _ _).mp h).trans ((edges _ _).mp (sk.alt.flip nz)).symm)
        rw [no,zero_mul]
    exact hv.1 i hi

theorem odd_display {w : Web K s} {P : s.Slice → Finset V}
    (e : Strips A s w P) (alt : Alt A) {Q : Mat (Fin n) K}
    {mate : Fin n → Fin n} (sk : Skew Q) (edges : ∀ i j, Q i j ≠ 0 ↔ j = mate i)
    (x : s.Slice) :
    s.Feasible K (w,Q) x ↔ Reg A (P x) ∧ ∀ i ∈ s.top x, mate i ∈ s.top x :=
  and_congr (e.regular alt x).symm (matching_reg sk edges _)

end FastLDMI.Blocking.Root
