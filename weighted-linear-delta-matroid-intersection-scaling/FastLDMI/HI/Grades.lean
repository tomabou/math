import FastLDMI.HI.Levels

/-!
# Integrality of a frozen search

The search contracts each real pair when it is first discovered. At
the start of a round, a real pair directly in the root is therefore
unseen. Its two doubled levels both equal d+1. Every other real pair
has two positive even doubled levels.
-/
namespace FastLDMI.HI.Frozen
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]

def Grade (d : ℕ) (x : ℤ) := 0 ≤ x ∧ x ≤ 2 * (d : ℤ) ∧ Even x

structure Grades (F : Frozen T I R K) (d : ℕ) : Prop where
  auxiliary : ∀ j ∈ F.used, Grade d (F.level d (bud j)) ∧ Grade d (F.level d (tip j))
  real : ∀ i, (Clear F.cuts (fst i) ∧ Clear F.cuts (snd i) ∧
       F.level d (fst i) = (d : ℤ)+1 ∧ F.level d (snd i) = (d : ℤ)+1) ∨
    ((∃ e ∈ F.cuts, fst i ∈ e.1 ∧ snd i ∈ e.1) ∧
       2 ≤ F.level d (fst i) ∧ Grade d (F.level d (fst i)) ∧
       2 ≤ F.level d (snd i) ∧ Grade d (F.level d (snd i)))

variable {F : Frozen T I R K} {d : ℕ} {i : I} {j : R}
    {x : V T I R} {e : Finset (V T I R) × ℕ}

theorem Grades.root_real (g : Grades F d) (off : Clear F.cuts (fst i)) :
    F.level d (fst i) = (d : ℤ)+1 ∧ F.level d (snd i) = (d : ℤ)+1 := by
  rcases g.real i with k|⟨⟨u,h,a,_⟩,_⟩
  · exact k.2.2
  exact False.elim (off u h a)

theorem Grades.on_real (g : Grades F d) (he : e ∈ F.cuts) (a : fst i ∈ e.1) :
    2 ≤ F.level d (fst i) ∧ Grade d (F.level d (fst i)) ∧
    2 ≤ F.level d (snd i) ∧ Grade d (F.level d (snd i)) :=
  ((g.real i).resolve_left (fun l => l.1 _ he a)).2

variable [Field K] [Fintype T] [Fintype I] [Fintype R]
    {M : Mat (Axes T I) K}

theorem Grades.on_shell (g : Grades F d) (v : F.Valid M d) (he : e ∈ F.cuts) (a : x ∈ e.1) :
    Grade d (F.level d x) := by
  have h := v.dual.proper e he
  rcases x with t|((i|r)|(i|r))
  · exact False.elim (h.no_root t a)
  · exact (g.on_real he a).2.1
  · apply (g.auxiliary r _).1
    obtain ⟨w,s,k,_,sub,_,q⟩ := h
    change bud r ∈ e.1 at a
    rw [q] at a
    exact sub (mem_bud.mp ((mem_insert.mp a).resolve_left (bud_ne_tip _ _)))
  · exact (g.on_real he ((h.real i).mpr a)).2.2.2
  · apply (g.auxiliary r _).2
    obtain ⟨w,s,k,hw,sub,_,q⟩ := h
    change tip r ∈ e.1 at a
    rw [q] at a
    rcases mem_insert.mp a with p|p
    · simp [tip] at p
      exact p.symm ▸ hw
    exact sub (mem_tip.mp p)

end FastLDMI.HI.Frozen
