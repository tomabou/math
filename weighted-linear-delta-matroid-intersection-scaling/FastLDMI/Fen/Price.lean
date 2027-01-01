import FastLDMI.Fen.Frame

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Fen
open Global.Finder Arms Polar Shoal
noncomputable section

variable {V X K : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Field K] {s : Slots V} {δ : Finset X} {ι : V → X} {π : X → V}
    {x y : V → K} {u v : X → K} {i j k p : V} {z : X} {Q : X → ℤ} {q : V → ℤ}
    {a n m l : ℕ}

open TJ
variable {d : Frame δ ι π} {q₀ : ∀ i, Q (ι i) = q i}
    {t : Finset X} {f : Fin m → X → K} {c : ℕ → ℤ}


def colored (q : V → ℤ) (z : ℤ) (x : V → K) := ∀ i, x i ≠ 0 → q i = z

theorem shaded {r z : ℤ} (e : colored q z x) :
    Drift.shade q r y ⬝ᵥ x = if r = z then y ⬝ᵥ x else 0 := by
  split
  · next a =>
    apply Finset.sum_congr rfl
    intro i _
    by_cases n : x i = 0
    · simp [n]
    simp [Drift.shade,a,e i n]
  next a =>
    apply Finset.sum_eq_zero
    intro i _
    by_cases n : x i = 0
    · simp [n]
    simp [Drift.shade,e i n,Ne.symm a]

theorem color (g : Basin.Scoped t Q u) : ∃ z, colored Q z u := by
  obtain ⟨z,h,_⟩ := Loom.grade_exists g.2 g.1 (subset_univ _)
  exact ⟨_,fun i => h i (mem_univ _)⟩

theorem quiet (g : Basin.Scoped t Q u) (e : v ⬝ᵥ u = 0) (z : ℤ) :
    Drift.shade Q z v ⬝ᵥ u = 0 := by
  obtain ⟨_,h⟩ := color g
  simp [shaded h,e]

def widen {α : Type} (f : Fin m → α) (z : α) (n : ℕ) :=
  if h : n < m then f ⟨n,h⟩ else z

theorem widen_at {α : Type} (f : Fin m → α) (z : α) (i : Fin m) :
    widen f z i.val = f i := by simp [widen]

def cash (δ : Finset X) (π : X → V) (f : Fin m → X → K) (x : V → K) :=
  widen (TF.row f (fill δ π x)) 0

def roots (ι : V → X) (f : Fin m → X → K) (j : ℕ) :=
  widen f 0 j ∘ ι

theorem cash_lt (g : cash δ π f x n ≠ 0) : n < m := by
  by_contra t
  simp [cash,widen,t] at g

include d
theorem cash_eq (x : V → K) (i : ℕ) : cash δ π f x i = x ⬝ᵥ roots ι f i := by
  rw [roots,Frame.dot (d:=d)]
  unfold cash widen
  split
  · rfl
  simp

include q₀
theorem colored_sources (w : ∀ i, Basin.Scoped t Q (f i)) :
    ∃ c : ℕ → ℤ, ∀ j, colored q (c j) (roots ι f j) := by
  choose b hb using (fun i => color (w i))
  refine ⟨widen b 0,fun j i u => ?_⟩
  rw [←q₀]
  unfold roots widen at *
  split at u <;> simp only [Function.comp_apply] at u
  · next x => rw [dif_pos x];exact hb _ _ u
  contradiction


end
end FastLDMI.Fen
