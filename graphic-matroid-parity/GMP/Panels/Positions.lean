import GMP.Panels.Layer

/-!
# Array coordinates for a numerical path
-/

namespace GMP.Panels.Commit

open GMP.Cost UMP.Root

abbrev Positions (X : Type) := ℕ → Pair X

variable {R X : Type} {n h i j : ℕ} {B : Board R}
  {a : Stack.Buffer} {s : Positions (Fin n)} {q p : Positions R}

def trace (s : Positions X) (len : ℕ) := (List.range len).reverse.map s

def Holds (a : Stack.Buffer) (s : Positions (Fin n)) (h : ℕ) : Prop :=
  ∀ d, d ≤ h → a[d]? = some (both Fin.val (s d))

theorem trace_succ (v : Positions X) (len : ℕ) : trace v (len+1) = v len :: trace v len := by
  simp [trace,List.range_succ]

theorem trace_length (v : Positions X) (len : ℕ) : (trace v len).length = len := by simp [trace]

theorem stored (len : ℕ) : Stack.Stored a (trace s len) ↔
    ∀ d, d < len → a[d]? = some (both Fin.val (s d)) := by
  induction len with
  | zero => simp [trace,Stack.Stored]
  | succ len ih =>
    rw [trace_succ]
    change (a[(trace s len).length]? = some ((s len).1.val,(s len).2.val) ∧
      Stack.Stored a (trace s len)) ↔ _
    rw [trace_length,ih]
    constructor
    · rintro ⟨e,rest⟩ d hd
      by_cases h : d = len
      · subst d
        exact e
      exact rest d (by omega)
    · exact fun all => ⟨all _ (by omega),fun d hd => all d (by omega)⟩

theorem stored_iff : Stack.Stored a (trace s (h+1)) ↔ Holds a s h :=
  (stored (h+1)).trans (by simp only [Holds,Nat.lt_succ_iff])

theorem Holds.set (h₀ : Holds a s h) (d : ℕ) (bound : d ≤ h) (u : Pair (Fin n)) :
    Holds (a.setIfInBounds d (both Fin.val u)) (Function.update s d u) h := by
  have ok : d < a.size := (Array.getElem?_eq_some_iff.mp (h₀ d bound)).choose
  intro k hk
  by_cases e : k = d
  · subst k
    simp [Array.setIfInBounds,ok]
  · simpa [Array.setIfInBounds,ok,Array.getElem?_set,e,Ne.symm e] using h₀ k hk

/-- A pair at each depth, written as a function to simplify single-cell edits. -/
structure Track (B : Board R) (h : ℕ) (p : Positions R) : Prop where
  source : B.level (p 0).1 = 0 ∧ B.level (p 0).2 = 0 ∧
    B.source (p 0).1 = true ∧ B.source (p 0).2 = true ∧ (p 0).1 ≠ (p 0).2
  minor : ∀ d, d < h → Cross (B.A (p (d+1)).1) (B.A (p (d+1)).2)
    (p d).1 (p d).2

namespace Track

def path (u : Track B h p) : B.Path h := ⟨p,u.source,u.minor⟩

theorem congr (u : Track B h p) (same : ∀ d, d ≤ h → q d = p d) :
    Track B h q := by
  constructor
  · rw [same _ (Nat.zero_le _)]
    exact u.source
  intro d bound
  rw [same _ bound,same _ bound.le]
  exact u.minor d bound

theorem joint (u : Track B h p) (bound : i < h) :
    Joint B.A h (i+1) (p i) (p (i+1)) (p (higher h (i+1))) := by
  refine ⟨u.minor i bound,?_⟩
  intro more
  rw [higher,ite_eq_right more.ne]
  exact u.minor _ more

theorem edit (u : Track B h p) (same : ∀ d, d ≠ i+1 → q d = p d)
    (new : Joint B.A h (i+1) (p i) (q (i+1)) (p (higher h (i+1)))) :
    Track B h q := by
  constructor
  · rw [same _ (by omega)]
    exact u.source
  intro d bound
  by_cases e : d = i
  · subst d
    rw [same i (by omega)]
    exact new.inlet
  by_cases f : d = i+1
  · subst d
    have g := new.outlet bound
    rw [higher,ite_eq_right bound.ne] at g
    rw [same (i+1+1) (by omega)]
    exact g
  rw [same _ (by omega),same _ f]
  exact u.minor _ bound

end Track
end GMP.Panels.Commit
