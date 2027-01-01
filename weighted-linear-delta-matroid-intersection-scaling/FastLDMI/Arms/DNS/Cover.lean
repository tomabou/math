import FastLDMI.Arms.DNS.BFS
import FastLDMI.Arms.DNS.Low
import FastLDMI.Arms.DNS.High
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Completeness of the two tests at one threshold -/

variable {l xs : List V} {mate : V → V} {adj : V → List V} {T : Seg V}
    {G : Gauge V}
variable {root : V → Bool} {F H : V → Stamp V} {v : V}
variable [DecidableEq K]


omit [DecidableEq K] in
theorem cut_other (z : Alt B) (m : Whole h s) (p : Side h B s u) : Side h B s (s \ u) := by
  obtain ⟨f,g,c⟩ := p.split
  have h : s \ (s \ u) = u := by
    ext i
    by_cases q : i ∈ u
    · simp [q,p.proper.1 q]
    simp [q]
  refine ⟨⟨sdiff_subset,?_⟩,sdiff_nonempty.mpr p.proper.2,m.diff p.whole,g,-f,?_⟩
  · intro w
    obtain ⟨i,q⟩ := p.nonempty
    exact (mem_sdiff.mp (w (p.proper.1 q))).2 q
  rw [h]
  exact c.swap z

theorem Roots.cases (r : Roots B s a root) (g : Levels h B s root F)
    (z : Alt B) (w : Whole h s) (k : ℕ) (p : Side h B s u) (e : u.card ≤ a) :
    (high h B s k a).accept u ∨
    ∃ t, (low h B s root F k a).accept t ∧ t.Nonempty := by
  obtain ⟨v,b,y⟩ := r.one
  rcases r.shape with x|⟨j,b',x⟩
  · by_cases d : ∃ i ∈ u, 3*a < degree B s i
    · exact Or.inl ⟨p,e,d⟩
    right
    apply g.candidate z w b y p
    intro i m
    cases c : root i with
    | false => rfl
    | true => exact (d ⟨i,m,x i (p.proper.1 m) c⟩).elim
  right
  by_cases d : j ∈ u
  · apply g.candidate z w b y (cut_other z w p)
    intro i m
    obtain ⟨f,t⟩ := mem_sdiff.mp m
    cases c : root i with
    | false => rfl
    | true => exact (t ((x _ f c).symm ▸ d)).elim
  apply g.candidate z w b y p
  intro i m
  cases c : root i with
  | false => rfl
  | true => exact (d ((x _ (p.proper.1 m) c) ▸ m)).elim

def Detect (h : V → V) (B : Matrix V V K) (s : Finset V) (a : ℕ) : Option (List V) → Prop
  | none => ∀ t, Side h B s t → a < t.card
  | some l => l.Nodup ∧ Side h B s l.toFinset

def priority {α : Type} : Option α → Option α → Option α
  | some a,_ => some a
  | none,b => b

theorem detection {p q : Option (List V)} (r : Roots B s a root) (g : Levels h B s root F)
    (z : Alt B) (w : Whole h s)
    (u : Outcome h B (high h B s k a) p) (v : Outcome h B (low h B s root F k a) q) :
    Detect h B s a (priority p q) := by
  cases p with
  | some _ => exact u
  | none =>
    cases q with
    | some _ => exact v
    | none =>
      intro t y
      apply lt_of_not_ge
      intro c
      rcases r.cases g z w k y c with b|⟨s,h,n⟩
      · exact u t b y.nonempty
      exact v s h n

end FastLDMI.Arms.DNS
