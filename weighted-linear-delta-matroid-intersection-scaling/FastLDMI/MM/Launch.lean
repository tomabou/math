import FastLDMI.MM.Recursive

/-! Zero extension and a uniform entry point. A single stack of dimensions
is shared across the elimination and the two final products. -/

namespace FastLDMI.MM.Schur

open Matrix Expr

variable {F A B : Type} [Field F] [DecidableEq F] {m n h : ℕ}

def dimensions (m n : ℕ) := Dimensions.build 2 2 2 2 (by decide) (max m n + 1)

def depth (m n : ℕ) := (dimensions m n).value.height

theorem fits (m n : ℕ) :
    m ≤ width (depth m n) ∧ n ≤ width (depth m n) ∧
    width (depth m n) ≤ 2 * (max m n + 1) := by
  obtain ⟨hlo,hhi⟩ := Dimensions.build_height (a := 2) (b := 2) (c := 2)
    (q := 2) (by decide) (show 1 ≤ max m n + 1 by omega)
  rw [width_eq]
  exact ⟨(le_max_left _ _).trans ((Nat.le_succ _).trans hlo.le),
    (le_max_right _ _).trans ((Nat.le_succ _).trans hlo.le),hhi⟩

abbrev Entry (F A B : Type) [Field F] [DecidableEq F] (m n : ℕ) :=
  ∀ h, m ≤ width h → n ≤ width h → Expr F (Frame h × A) B

/-- Read both input lengths, compare and select the maximum, increment it,
build and bind the stack, load the height and the frame, write the input
pair, dispatch the program. -/
def launch (s : Seed) (p : Entry F A B m n) (x : A) : Result B :=
  let d := dimensions m n
  let z := (p d.value.height (fits m n).1 (fits m n).2.1).run s (d.value.stack,x)
  ⟨z.value, 2 + 2 + 1 + d.cost + 1 + 2 + 2 + 1 + z.cost⟩

theorem launch_eq {s : Seed} (hs : Good s) (p : Entry F A B m n) (x : A) :
    let t := p (depth m n) (fits m n).1 (fits m n).2.1
    launch s p x =
      ⟨t.val ((dimensions m n).value.stack,x),13 + 27*(depth m n) + t.work s⟩ := by
  simp only [launch, run_eq hs, dimensions, depth, Dimensions.build_cost]
  congr 1
  omega

theorem launch_unique (s : Seed) (p : Entry F A B m n) (x : A) :
    ∃! z, launch s p x = z :=
  ⟨launch s p x, rfl, fun _ h => h.symm⟩

def solution (m n h : ℕ) : Expr F (Frame h × Rect F m n) (Rect F n m) :=
  ((fst.pair (snd.pipe (resize (width h) (width h)))).pipe (recursive h)).pipe (resize n m)

theorem solution_val (d : Frame h) (x : Rect F m n) :
    (solution m n h).val (d,x) =
      reshape n m (inverse h (reshape (width h) (width h) x)) := by
  simp only [solution, pipe, resize_val, pair, fst, snd, recursive_val]

theorem solution_profile (hm : m ≤ width h) (hn : n ≤ width h)
    (d : Frame h) (x : Rect F m n) : Profile x ((solution m n h).val (d,x)) := by
  rw [solution_val]
  exact (inverse_profile _ _).crop hm hn

def generalized (s : Seed) (x : Rect F m n) : Result (Rect F n m) :=
  launch (m := m) (n := n) s (fun h _ _ => solution m n h) x

theorem generalized_profile {s : Seed} (hs : Good s) (x : Rect F m n) :
    Profile x (generalized s x).value := by
  rw [generalized,launch_eq hs]
  exact solution_profile (fits m n).1 (fits m n).2.1 _ _

end FastLDMI.MM.Schur
