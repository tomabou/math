import BDBounds

/-!
# Observations retained during the search

An observation is a polynomial in a fixed list together with an
increasing tuple. Its value can be checked at the current center.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank
open scoped Classical

variable {F : Type} [Field F] {d n h base : ℕ} {s : Budget d}

abbrev Watch (s : Budget d) (n : ℕ) := (t : ↥s.2) × Inc t.val.arity n

def count (s : Budget d) (n : ℕ) := s.2.card * (n+1) ^ s.2.sup Test.arity

def height (s : Budget d) (base : ℕ) :=
  max base (s.2.sup (fun t => t.poly.totalDegree))

def limit (s : Budget d) (n base : ℕ) :=
  count s n * cost d n (height s base) + cost d n (height s base)

lemma card_watch (s : Budget d) (n : ℕ) : Fintype.card (Watch s n) ≤ count s n := by
  have b (t : ↥s.2) : Fintype.card (Inc t.val.arity n) ≤ (n+1) ^ s.2.sup Test.arity := by
    have c := Fintype.card_le_of_injective
      (fun f : Inc t.val.arity n => (f : Fin t.val.arity → Fin n))
      (fun _ _ e => RelEmbedding.ext (congrFun e))
    simp only [Fintype.card_fun, Fintype.card_fin] at c
    exact (c.trans (Nat.pow_le_pow_left (Nat.le_succ _) _)).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Finset.le_sup (f := Test.arity) t.property))
  unfold Watch
  rw [Fintype.card_sigma]
  simpa [count] using (Finset.sum_le_card_nsmul Finset.univ
    (fun t : ↥s.2 => Fintype.card (Inc t.val.arity n)) _ (fun t _ => b t))

def Watch.lit (a : Watch s n) (D : Data d n F) : Prop := a.1.val.Lit D a.2
def Watch.deg (a : Watch s n) := a.1.val.poly.totalDegree
def Watch.value (a : Watch s n) (D : Data d n F) (M : Block d n F) : F :=
  onData (pull (flatMat (square D + square D * M * square D)) a.2) a.1.val.poly

lemma Watch.deg_le (a : Watch s n) (base : ℕ) : a.deg ≤ height s base :=
  le_trans (Finset.le_sup (f := fun t : Test d => t.poly.totalDegree) a.1.property)
    (le_max_right _ _)

lemma Watch.fits (a : Watch s n) (D : Data d n F) : Fits a.deg (a.value D) :=
  Fits.test D a.1.val a.2

lemma Watch.hit (a : Watch s n) (D : Data d n F) (x : Point n F) :
    Hit D (a.value D) x ↔ Reg D x ∧ a.lit (change D x) := Iff.rfl

def keeps (s : Budget d) (D : Data d n F) (x : Point n F) : Prop :=
  ∀ a : Watch s n, a.lit D → Hit D (a.value D) x

lemma keeps_zero (s : Budget d) (D : Data d n F) : keeps s D 0 := by
  intro a ha
  rw [Watch.hit,change_zero]
  exact ⟨by simp,ha⟩

lemma keeps_along (s : Budget d) (D : Data d n F) (base : ℕ) :
    Along (count s n * cost d n (height s base)) (keeps s D) := by
  apply Along.widen _ (Nat.mul_le_mul_right _ (card_watch s n))
  exact Along.finite fun a => Along.imp _ (((a.fits D).up (a.deg_le base)).along D)

def marks (s : Budget d) (D : Data d n F) := Finset.univ.filter fun a : Watch s n => a.lit D

def score (s : Budget d) (D : Data d n F) := (marks s D).card

lemma score_le (s : Budget d) (D : Data d n F) : score s D ≤ count s n :=
  (Finset.card_le_univ _).trans (card_watch s n)

lemma keeps.grow {D : Data d n F} {x : Point n F} (keep : keeps s D x)
    {a : Watch s n} (miss : ¬ a.lit D) (now : Hit D (a.value D) x) :
    score s D < score s (change D x) := by
  have sub : marks s D ⊆ marks s (change D x) := by
    intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (keep b (Finset.mem_filter.mp hb).2).2⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset sub]
  exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,now.2⟩,fun ha =>
    miss (Finset.mem_filter.mp ha).2⟩

end BoundedRank
