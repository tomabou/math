import FastLDMI.Even.Marker

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Even
open Star
noncomputable section

variable {I V K : Type} [Fintype I] [DecidableEq I] [Field K]
    [Fintype V] [DecidableEq V] {A : Mat I K} {S T U : Finset I}
    {x y h i : I} {d t u : Finset V} {p j : V} {l m n : ℕ}

open MvPolynomial
variable {a b z : MvPolynomial V K} {c : K}

open Sum
variable {D : Mat (Axes I V) K} {R : Finset (Axes I V)} {s : Finset V}


open Pf

theorem mark_exists (w : Alt D) (y : Disjoint R (pool I d)) (e : s ⊆ d) :
    ∃ a, mark D R d s a := by
  induction s using Finset.induction_on generalizing d with
  | empty => exact ⟨_,start w R d⟩
  | @insert p s f ih =>
    obtain ⟨_,k⟩ := ih y ((subset_insert _ _).trans e)
    have b : s ⊆ d.erase p := by grind
    have a₁ : Disjoint R (pool I (d.erase p)) :=
      Disjoint.mono_right (pool_mono (I:=I) (erase_subset p d)) y
    obtain ⟨_,u⟩ := ih a₁ b
    obtain ⟨_,n⟩ := step w y (e (mem_insert_self _ _)) f k u
    exact ⟨_,n⟩

def low (D : Mat (Axes I V) K) (d : Finset V) (R : Finset (Axes I V)) (l : ℕ) :=
  ∃ u ⊆ d, u.card ≤ l ∧ Reg D (R ∪ pool I u)

theorem low_zero :
    low D d R 0 ↔ Reg D R := by simp [low,pool,axes]

theorem low_mono (w : low D d R m) (e : m ≤ l) : low D d R l := by
  obtain ⟨t,a,b,g⟩ := w
  exact ⟨t,a,b.trans e,g⟩

def poly (D : Mat (Axes I V) K) (d : Finset V) (R : Finset (Axes I V))
    (a : MvPolynomial V K) :=
  Generic.embed V K a = pf (expanded D d) (R ∪ pool I d) ∧
    a.totalDegree ≤ d.card ∧ ∀ l, reaches d.card l a ↔ low D d R l

theorem poly_exists (w : Alt D) (y : Disjoint R (pool I d)) : ∃ a, poly D d R a := by
  obtain ⟨a,b,_,c,f⟩ := mark_exists w y Subset.rfl
  exact ⟨a,b,c,fun l => by simpa [hit,low] using f l⟩

theorem poly.nil (w : poly D d R a) (v : ¬ low D d R d.card) :
    Pf.pf (expanded D d) (R ∪ pool I d) = 0 := by
  rw [←w.1]
  have n : a = 0 := by
    by_contra y
    exact v ((w.2.2 _).mp ⟨y,Nat.le_add_left _ _⟩)
  rw [n,map_zero]


end
end FastLDMI.Even
