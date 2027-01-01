import FastLDMI.Scan.Valid

/-!
# The first direction to touch a true component

There is no need to store this direction in the algorithm. A confirmed
direction inside the component has a strictly earlier parent touching
the same component, so the first such direction comes from outside.
-/
open Matrix
open scoped Matrix
namespace FastLDMI.Scan.State
open Star
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {M : Model D} {s : State V K} {a b : Option V}
  {i j k : V} {v : V → K}

def away (M : Model D) (i : V) : Option V → Prop
  | none => True
  | some j => ¬M.near i j

def touch (s : State V K) (M : Model D) (i : V) (a : Option V) :=
  s.known a ∧ ∃ j, M.near i j ∧ s.row D a j ≠ 0

def gate (s : State V K) (M : Model D) (i : V) (a : Option V) :=
  s.touch M i a ∧ ∀ b, s.touch M i b → s.rank a ≤ s.rank b

theorem touch_of {v : V → K} (inc : M.Within i v) (q : s.known a)
    (hit : s.row D a ⬝ᵥ v ≠ 0) : s.touch M i a := by
  refine ⟨q,?_⟩
  by_contra h
  apply hit
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases e : v j = 0
  · rw [e,mul_zero]
  · have y : s.row D a j = 0 := by by_contra t; exact h ⟨j,inc _ e,t⟩
    rw [y,zero_mul]

namespace Valid
variable (h : s.Valid M)
include h

theorem external (q : s.known a) (e : away M i a) : M.External i (s.row D a) := by
  rcases a with _|j
  · exact .inl rfl
  · refine .inr ⟨s.vector j,h.sound q,?_,rfl⟩
    intro k g
    have n : j ≠ k := by rintro rfl; exact e g
    have b : s.side j ≠ k := by
      rintro rfl; exact e (h.facts.trans g (h.linked (h.local_col q)))
    rw [vector,col,Pi.sub_apply,Pi.smul_apply,delta,delta,if_neg n,if_neg b,smul_zero,sub_zero]

theorem trial_within (i : V) : M.Within i (s.trial D i) := by
  intro j n
  by_cases e : i = j
  · subst j; exact h.facts.reflex _
  by_cases f : s.tag i = j
  · subst j; exact h.key _
  exact (n (by rw [trial,col,Pi.sub_apply,Pi.smul_apply,delta,delta,if_neg e,if_neg f,
    smul_zero,sub_zero])).elim

theorem true_out (e : away M i a) : s.outside i a := by
  rcases a with _|j
  · trivial
  · exact fun g => e (h.linked g.symm)

theorem parent_touch (e : s.active i) : s.touch M i (s.parent i) :=
  ⟨h.prev e,s.tag i,h.key i,h.label_touch e⟩

theorem touch_move (e : M.near i j) (g : s.touch M i a) : s.touch M j a := by
  obtain ⟨x,k,y,z⟩ := g
  exact ⟨x,k,h.facts.trans (h.facts.symm e) y,z⟩

theorem gate_exists (e : s.active i) : ∃ a, s.gate M i a := by
  classical
  let x := Finset.univ.filter (s.touch M i)
  have g : x.Nonempty := ⟨s.parent i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.parent_touch e⟩⟩
  obtain ⟨a,y,q⟩ := Finset.exists_min_image x s.rank g
  exact ⟨a,(Finset.mem_filter.mp y).2,fun b hb =>
    q b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)⟩

theorem gate_out (g : s.gate M i a) : away M i a := by
  rcases a with _|j
  · trivial
  intro f
  have z := g.1.1
  have e := h.parent_touch (h.eligible (i := j) z).active
  exact Nat.not_le.mpr (h.before z) (g.2 _ (h.touch_move (h.facts.symm f) e))

theorem gate_le (g : s.gate M i a) (e : M.near i j) (u : s.active j) :
    s.rank a ≤ s.born j :=
  g.2 _ (h.touch_move (h.facts.symm e) (h.parent_touch u))

theorem gate_read (g : s.gate M i a) (hot : M.hot i) (inc : M.Within i v) :
    M.good v ↔ s.row D a ⬝ᵥ v = 0 := by
  obtain ⟨q,j,y,z⟩ := g.1
  exact h.facts.active (h.facts.heat y hot)
    (h.facts.external y (h.external q (h.gate_out g))) z (h.facts.within y inc)

theorem gate_detect (g : s.gate M i a) (hot : M.hot i) (inc : M.Within i v)
    (q : s.known b) (e : away M i b) (hit : s.row D b ⬝ᵥ v ≠ 0) :
    s.row D a ⬝ᵥ v ≠ 0 := by
  obtain ⟨_,j,y,z⟩ := touch_of inc q hit
  intro zero
  exact hit ((h.facts.active (h.facts.heat y hot)
    (h.facts.external y (h.external q e)) z (h.facts.within y inc)).mp
    ((h.gate_read g hot inc).mpr zero))

theorem previous (live : s.active i) (hot : M.hot i)
    (t : s.touch M i b) (lt : s.rank b < s.born i) :
    ∃ j, s.parent i = some j ∧ M.near i j := by
  obtain ⟨a,g⟩ := h.gate_exists live
  have r : ¬away M i (s.parent i) := by
    intro e
    have eq := h.gate_detect g hot (h.facts.unit (h.key _)) (h.prev live) e
      (by rw [dot_unit]; exact h.label_touch live)
    rw [dot_unit] at eq
    exact lt.not_ge (le_trans (h.book.early g.1.1 eq) (g.2 _ t))
  cases p : s.parent i with
  | none => rw [p] at r; exact (r trivial).elim
  | some j => rw [p] at r; exact ⟨j,rfl,not_not.mp r⟩

end Valid
end FastLDMI.Scan.State
