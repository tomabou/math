import FastLDMI.HI.Space
import FastLDMI.Core.Entry
import FastLDMI.Core.Shortest

/-!
# Dual certificate for every completed round

Potentials and cut lengths are doubled relative to the half-integral
normalization. A physical pair then contributes exactly two, while a
selected auxiliary pair pays the distance between its endpoints. Each
cut meets the selected table in an odd number of positions, independently
of the physical pairs selected. The auxiliary contributions cancel the
entire cut tax in the lower bound for any regular principal minor.
-/
namespace FastLDMI.HI
open LDMI Finset Sum

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]

/-- A non-root cut contains no terminals and splits just one auxiliary
pair. That pair is split with the tip in the cut. -/
def ProperCut (a : Finset R) (C : Finset (V T I R)) : Prop :=
  ∃ (r : R) (e : Finset I) (b : Finset R),
    r ∈ a ∧ b ⊆ a ∧ r ∉ b ∧ C = insert (tip r) (slots ∅ e b)

variable {a : Finset R} {C : Finset (V T I R)} {L : CutList (V T I R)}

theorem ProperCut.odd (h : ProperCut a C) (t : Finset T) (d : Finset I) :
    (slots t d a ∩ C).card % 2 = 1 := by
  obtain ⟨r,e,b,hr,sub,nb,rfl⟩ := h
  have eq : slots t d a ∩ insert (tip r) (slots ∅ e b) =
      insert (tip r) (slots (∅ : Finset T) (d ∩ e) b) := by
    rw [inter_insert_of_mem (mem_tip.mpr hr)]
    congr 1
    ext i
    rcases i with _|((_|_)|(_|_)) <;> simp [slots] <;> grind
  rw [eq,card_insert_of_notMem (by simpa using nb),slots_card,card_empty]
  omega

theorem ProperCut.sum (h : ProperCut a C) (q : ℕ) :
    (∑ j ∈ a, if bud j ∈ C ↔ tip j ∈ C then (0 : ℤ) else (q : ℤ)) = q := by
  obtain ⟨r,e,b,hr,_,nb,rfl⟩ := h
  rw [sum_eq_single_of_mem r hr]
  · simp [nb]
  · intro i _ ne
    simp [bud,tip,slots,ne]

theorem aux_eq_tax (h : ∀ u ∈ L, ProperCut a u.1) (t : Finset T) (d : Finset I) :
    (∑ j ∈ a, CutList.dist L (bud j) (tip j)) = CutList.tax L (slots t d a) := by
  induction L with
  | nil => simp [CutList.dist]
  | cons u l ih =>
    rw [List.forall_mem_cons] at h
    have dist (i j : V T I R) : CutList.dist (u::l) i j =
        (if i ∈ u.1 ↔ j ∈ u.1 then 0 else (u.2 : ℤ)) + CutList.dist l i j := by
      simp [CutList.dist]
    simp only [dist,sum_add_distrib,h.1.sum,ih h.2,CutList.tax_cons,h.1.odd,if_true]

variable [Field K]

structure Safe (B : Mat (V T I R) K) (a : Finset R) (L : CutList (V T I R))
    (p : V T I R → ℤ) (d : ℕ) : Prop where
  proper : ∀ u ∈ L, ProperCut a u.1
  terminal : ∀ i, p (root i) = -(d : ℤ)
  real : ∀ i, p (fst i) + p (snd i) = 2
  auxiliary : ∀ j ∈ a, p (bud j) + p (tip j) = CutList.dist L (bud j) (tip j)
  lower : ∀ x y, Edge B x y → CutList.dist L x y ≤ p x + p y

variable {B : Mat (V T I R) K} {p : V T I R → ℤ} {d : ℕ}

theorem Safe.balance (h : Safe B a L p d) (t : Finset T) (s : Finset I) :
    (∑ x ∈ slots t s a, p x) =
      CutList.tax L (slots t s a) + 2 * s.card - (t.card : ℤ) * d := by
  have r (i : I) : pairSum p (.inl i) = 2 := h.real i
  have z (x : T) : terminalSum p x = d := by
    change -p (root x) = _
    rw [h.terminal,neg_neg]
  have u : (∑ j ∈ a, pairSum p (.inr j)) = CutList.tax L (slots t s a) :=
    (sum_congr rfl h.auxiliary).trans (aux_eq_tax h.proper t s)
  rw [slots,sum_axes,sum_disjSum,u]
  simp only [r,z,sum_const,nsmul_eq_mul,slots]
  ring

variable [Fintype T] [Fintype I] [Fintype R] {A : Mat (Axes T I) K}

theorem Safe.bound (h : Safe B a L p d) (m : Same A B a)
    {t : Finset T} {s : Finset I} (reg : Reg A (axes t s)) :
    t.card * d ≤ 2 * s.card := by
  have z := CutList.bound_reg L p m.alt ((m.reg t s).mpr reg) h.lower
  rw [h.balance] at z
  exact_mod_cast (show (t.card : ℤ) * d ≤ 2 * s.card by omega)

theorem Safe.two (h : Safe B a L p d) (m : Same A B a)
    {t : Finset T} {s : Finset I} (reg : Reg A (axes t s)) (pair : t.card = 2) :
    d ≤ s.card := by
  have z := h.bound m reg
  rw [pair] at z
  omega

end FastLDMI.HI
