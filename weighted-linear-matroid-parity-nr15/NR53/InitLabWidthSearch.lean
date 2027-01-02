import NR53.RazorbillIndex
import NR53.ArchiveCost
import NR53.FrameRunRead

/-! Binary search returns a nondecreasing answer when success can only become less likely at each fixed midpoint. The stored thresholds need no ordering assumption. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial.Width
open Finset Archive.Wide Branched.Refill.Fast Branched.Refill.Fast.Frozen
variable {F X Y : Type} [Field F] [DecidableEq F]
  {n m i j k t d r u v : ℕ} {b : Bank F} {s : Seed F} {G : Mem (Pile F)}
  {I : Type*} {T W : I → ℝ} {x : I → X}

open Bisect

theorem search_good {f : ℕ → Bool} (e : f n = true) (k : ℕ) :
    Bisect.Good f n k (Bisect.trace f n k) := by
  induction k with
  | zero => exact ⟨Nat.zero_le _,le_rfl,e,fun h => False.elim (Nat.lt_irrefl _ h),
      by simp [Bisect.trace,NR53.scan]⟩
  | succ _ ih => exact ih.next

theorem search_mono {f g : ℕ → Bool} (e : f n = true) (u : g n = true)
    (p : ∀ j, g j = true → f j = true) :
    Bisect.boundary f n ≤ Bisect.boundary g n := by
  have h (k) : Bisect.trace f n k = Bisect.trace g n k ∨
      (Bisect.trace f n k).2 < (Bisect.trace g n k).1 := by
    induction k with
    | zero => exact .inl rfl
    | succ k ih =>
      let x := Bisect.trace f n k
      let y := Bisect.trace g n k
      change shrink x (f (Bisect.mid x)) = shrink y (g (Bisect.mid y)) ∨
        (shrink x (f (Bisect.mid x))).2 < (shrink y (g (Bisect.mid y))).1
      rcases ih with a|a
      · have q : x = y := a
        rw [q]
        by_cases z : g (Bisect.mid y) = true
        · exact .inl (by rw [z,p _ z])
        by_cases l : f (Bisect.mid y) = true
        · exact .inr (by simp [shrink,l,z])
        exact .inl (by simp [shrink,l,z])
      have q : x.1 ≤ x.2 := (search_good e k).order
      have r : y.1 ≤ y.2 := (search_good u k).order
      change x.2 < y.1 at a
      right
      unfold shrink Bisect.mid
      split_ifs <;> omega
  rcases h (Bisect.depth n) with q|q
  · exact (congrArg Prod.snd q).le
  exact q.le.trans (search_good u _).order

theorem which_mono (b : Bank F) (i : ℕ) : Monotone (which b i) := by
  intro j k h
  apply search_mono
  · simp [testAt]
  · simp [testAt]
  intro t
  by_cases v : t < b.1.2
  · simp only [testAt,v,decide_true,↓reduceIte,decide_eq_true_eq]
    exact fun y => h.trans_lt y
  simp [testAt,v]

end NR53.Front.Look.ScanEnv.Initial.Width
