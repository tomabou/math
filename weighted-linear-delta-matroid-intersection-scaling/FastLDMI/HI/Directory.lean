import FastLDMI.HI.Restart
import LDMI.Scale

/-!
# Rank directory rebuilt once for a scan

An inverse-rank array and the two endpoints of each occupied level
range are obtained by three passes over the vertices. Empty levels have
upper endpoint zero. The ranks in every nonempty range form a dense
interval since the labels in the table are ordered by level.
-/
namespace FastLDMI.HI
open LDMI Finset
variable {U : Type} [DecidableEq U]

structure Directory (U : Type) where
  lookup : ℕ → Option U
  low : ℕ → ℕ
  high : ℕ → ℕ

namespace Directory

def reverseRanks (r : U → ℕ) (l : List U) : ℕ → Option U :=
  l.foldr (fun i t => Function.update t (r i) (some i)) (fun _ => none)

def lower (r lev : U → ℕ) (A : Finset U) (n : ℕ) (l : List U) : ℕ → ℕ :=
  l.foldr (fun i t => if i ∈ A then Function.update t (lev i) (min (r i) (t (lev i)))
    else t) (fun _ => n)

def upper (r lev : U → ℕ) (A : Finset U) (l : List U) : ℕ → ℕ :=
  l.foldr (fun i t => if i ∈ A then Function.update t (lev i) (max (r i + 1) (t (lev i)))
    else t) (fun _ => 0)

def build (axis : Axis U) (r lev : U → ℕ) (A : Finset U) : Directory U :=
  ⟨reverseRanks r axis.indices, lower r lev A axis.len axis.indices,
    upper r lev A axis.indices⟩

variable {r : U → ℕ} {l : List U} {x : U}

omit [DecidableEq U] in
theorem read_rank (inj : Function.Injective r) (h : x ∈ l) :
    reverseRanks r l (r x) = some x := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    change Function.update (reverseRanks r l) (r a) (some a) (r x) = _
    by_cases eq : x = a
    · rw [eq,Function.update_self]
    rw [Function.update_of_ne (mt (@inj _ _) eq)]
    exact ih ((List.mem_cons.mp h).resolve_left eq)

theorem low_iff (r lev : U → ℕ) (A : Finset U) (n i t : ℕ) (l : List U) :
    lower r lev A n l i ≤ t ↔ n ≤ t ∨ ∃ x ∈ l, x ∈ A ∧ lev x = i ∧ r x ≤ t := by
  induction l with
  | nil => simp [lower]
  | cons x l ih =>
    change (if x ∈ A then Function.update (lower r lev A n l) (lev x)
      (min (r x) (lower r lev A n l (lev x))) else lower r lev A n l) i ≤ t ↔ _
    by_cases h : x ∈ A
    · rw [if_pos h]
      by_cases eq : i = lev x
      · subst i
        rw [Function.update_self,min_le_iff,ih]
        simp only [List.mem_cons]
        grind
      rw [Function.update_of_ne eq,ih]
      simp only [List.mem_cons]
      grind
    rw [if_neg h,ih]
    simp only [List.mem_cons]
    grind

theorem high_iff (r lev : U → ℕ) (A : Finset U) (i t : ℕ) (l : List U) :
    t < upper r lev A l i ↔ ∃ x ∈ l, x ∈ A ∧ lev x = i ∧ t ≤ r x := by
  induction l with
  | nil => simp [upper]
  | cons x l ih =>
    change t < (if x ∈ A then Function.update (upper r lev A l) (lev x)
      (max (r x+1) (upper r lev A l (lev x))) else upper r lev A l) i ↔ _
    by_cases h : x ∈ A
    · rw [if_pos h]
      by_cases eq : i = lev x
      · subst i
        rw [Function.update_self,lt_max_iff,ih]
        simp only [List.mem_cons]
        grind
      rw [Function.update_of_ne eq,ih]
      simp only [List.mem_cons]
      grind
    rw [if_neg h,ih]
    simp only [List.mem_cons]
    grind

end Directory

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {B : Board T I R K} {d m t : ℕ}
    {D : Directory (V T I R)} {i : V T I R}

structure Indexed (B : Board T I R K) (D : Directory (V T I R)) : Prop where
  ranks : Function.Injective B.rank
  small : ∀ i, B.rank i < Fintype.card (V T I R)
  lookup : ∀ i, D.lookup (B.rank i) = some i
  upper : ∀ l, D.high l ≤ Fintype.card (V T I R)
  band : ∀ i l, D.low l ≤ B.rank i ∧ B.rank i < D.high l ↔ i ∈ B.assigned ∧ B.level i = l

theorem Forest.directory (h : Forest B d) (axis : Axis (V T I R))
    (small : ∀ i, B.rank i < Fintype.card (V T I R)) :
    Indexed B (Directory.build axis B.rank B.level B.assigned) := by
  refine ⟨h.ranks,small,fun i => Directory.read_rank h.ranks (axis.contains i),?_,?_⟩
  · intro l
    by_contra! lt
    obtain ⟨i,_,_,_,le⟩ := (Directory.high_iff ..).mp lt
    exact (small i).not_ge le
  intro i l
  change Directory.lower B.rank B.level B.assigned axis.len axis.indices l ≤ B.rank i ∧
    B.rank i < Directory.upper B.rank B.level B.assigned axis.indices l ↔ _
  rw [Directory.low_iff,Directory.high_iff,axis.length_eq]
  constructor
  · rintro ⟨lo,j,_,lab,eq,le⟩
    obtain ⟨k,_,lk,ek,kl⟩ := lo.resolve_left (small i).not_ge
    have m : i ∈ B.assigned := by
      by_contra bad
      exact (h.later _ lab _ bad).not_ge le
    have := h.order _ lk _ m kl
    have := h.order _ m _ lab le
    exact ⟨m,by omega⟩
  rintro ⟨a,e⟩
  exact ⟨.inr ⟨i,axis.contains _,a,e,le_rfl⟩,i,axis.contains _,a,e,le_rfl⟩

namespace Indexed
variable (h : Indexed B D)
include h

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] [Field K] in
theorem all (lt : t < Fintype.card (V T I R)) :
    ∃ i, B.rank i = t ∧ D.lookup t = some i := by
  let e : V T I R → Fin (Fintype.card (V T I R)) := fun i => ⟨B.rank i,h.small i⟩
  have inj : Function.Injective e := fun _ _ m => h.ranks (congrArg Fin.val m)
  have onto := (Fintype.bijective_iff_injective_and_card e).mpr
    ⟨inj,by rw [Fintype.card_fin]⟩
  obtain ⟨i,m⟩ := onto.2 ⟨t,lt⟩
  have eq : B.rank i = t := congrArg Fin.val m
  exact ⟨i,eq,by rw [← eq,h.lookup]⟩

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] [Field K] in
theorem find (lt : t < Fintype.card (V T I R)) (read : D.lookup t = some i) :
    B.rank i = t := by
  obtain ⟨x,e,r⟩ := h.all lt
  rw [r] at read
  exact Option.some.inj read ▸ e

end Indexed
end FastLDMI.HI
