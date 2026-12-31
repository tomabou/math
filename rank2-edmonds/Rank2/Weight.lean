import Rank2.GridRank
import Rank2.Prepare

/-! Optimization over the grid. In a full enumeration we can even minimize
the cardinality of the support among all rank-preserving masks. This extra
guarantee is not assumed in the fast deletion pass. -/
set_option autoImplicit false
noncomputable section
namespace Rank2

namespace Support
variable {m : ℕ}

def elems (s : Support m) : Finset (Fin m) := Finset.univ.filter fun i => s i
def weight (s : Support m) := (elems s).card

@[simp] theorem mem_elems (s : Support m) (i : Fin m) : i ∈ elems s ↔ s i = true := by
  simp [elems]

theorem elems_mono : Monotone (elems (m := m)) := by
  intro s t h i hi
  exact (mem_elems t i).mpr (of_true h ((mem_elems s i).mp hi))

theorem weight_mono : Monotone (weight (m := m)) :=
  fun _ _ h => Finset.card_le_card (elems_mono h)

theorem weight_drop {s : Support m} {i : Fin m} (hi : s i = true) :
    weight (drop s i) < weight s := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (elems_mono (drop_le s i))).mpr
  exact ⟨i,(mem_elems _ _).mpr hi,by simp⟩

end Support

namespace Grid
open Pencil Compress Run
variable {K : Type} [Field K] {m n p r : ℕ}

abbrev Score (m : ℕ) := ℕ × ℕ × Support m
abbrev Scores (m : ℕ) := Both Index (Both Index (Mask m))

def score (B : Basic m K) (c : Word m) : Score m :=
  ((point B c).rank,Support.weight (active c),active c)

def Wins (x y : Score m) : Prop := y.1 ≤ x.1 ∧ (y.1 = x.1 → x.2.1 ≤ y.2.1)

theorem Wins.trans {x y z : Score m} (h : Wins x y) (k : Wins y z) : Wins x z :=
  ⟨k.1.trans h.1,fun e => (h.2 (by have := h.1; have := k.1; omega)).trans
    (k.2 (by have := h.1; have := k.1; omega))⟩

def Minimum (a : Data n p m K) (s : Support m) : Prop :=
  rank a s = rank a (Support.all m) ∧
  ∀ z, rank a z = rank a (Support.all m) → Support.weight s ≤ Support.weight z

theorem Minimum.optimal {a : Data n p m K} {s : Support m} (h : Minimum a s) :
    Optimal a s := by
  refine ⟨h.1,fun i hi => ?_⟩
  have hu := rank_mono a (Support.le_all (Support.drop s i))
  exact lt_of_le_of_ne hu fun e => (Support.weight_drop hi).not_ge (h.2 _ e)

theorem best {a : Data n p m K} {B : Basic m K} {c : Word m}
    (h : Universal (base a) (u a) (v a) r B)
    (hc : ∀ d : Word m, Wins (score B c) (score B d)) :
    r + (point B c).rank = 2*m + rank a (Support.all m) ∧ Minimum a (active c) := by
  have hmax (s : Support m) : 2*m + rank a s ≤ r + (point B c).rank := by
    obtain ⟨d,_,hd⟩ := maximum h s
    rw [← hd]
    exact Nat.add_le_add_left (hc d).1 _
  have he := Nat.le_antisymm (point_upper h c (Support.le_all _)) (hmax _)
  refine ⟨he,?_,?_⟩
  · have hu := point_upper h c le_rfl
    have hl := rank_mono a (Support.le_all (active c))
    exact Nat.le_antisymm hl (Nat.le_of_add_le_add_left (he.ge.trans hu))
  · intro z hz
    obtain ⟨d,hz',hd⟩ := maximum h z
    rw [hz, ← he] at hd
    exact ((hc d).2 (Nat.add_left_cancel hd)).trans (Support.weight_mono hz')

def count {W : Wire} (s : Support m) : List (Fin m) → Code W Index
  | [] => .number 0
  | i::l => .plus (.cond (.flag (s i)) (.number 1) (.number 0)) (count s l)

variable [DecidableEq K] {W : Wire}

theorem count_meets (h : K → ℕ) (x : W K) (s : Support m) (l : List (Fin m)) :
    Meets ((count s l).run h x) (l.map (fun i => if s i then 1 else 0)).sum
      (4*l.length+1) 0 := by
  induction l with
  | nil => exact ⟨rfl,le_rfl,le_rfl⟩
  | cons i l ih =>
    cases hi : s i <;>
      simp [count,hi,Code.run,Meets,Run.step,Run.bind,ih.1] <;>
      have := ih.2.1 <;> have := ih.2.2 <;> omega

theorem full_count (h : K → ℕ) (x : W K) (s : Support m) :
    Meets ((count s Finset.univ.toList).run h x) (Support.weight s) (4*m+1) 0 := by
  have hh := count_meets h x s Finset.univ.toList
  simpa [Support.weight,Support.elems,Finset.sum_boole] using hh

def label {W : Wire} (s : Support m) : Code W (Mask m) := .tab fun i => .flag (s i)

theorem label_meets (h : K → ℕ) (x : W K) (s : Support m) :
    Meets ((label s).run h x) s (3*m) 0 := by
  rw [show 3*m = Fintype.card (Fin m)*(1+2) by simp [Nat.mul_comm]]
  apply Code.tab_meets
  exact fun _ => ⟨rfl,le_rfl,le_rfl⟩

end Grid
end Rank2
