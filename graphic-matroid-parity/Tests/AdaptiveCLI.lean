import GMP.Adaptive.Trace
import GMP.Adaptive.Success
import Mathlib.Data.Nat.Size

/-!
# Comparing the displayed fixed and adaptive modes

A success at the original cutoff still returns exactly the same mask.
All event differences on such an input are confined to the measured
volume block. This includes successes at the enumeration stage.
-/

namespace GMP.Adaptive.Trace

open Execution Compact Screen

/-- Switching the comparison to a tautology can only change a rejected
last test. Both comparisons pay a single scalar event. -/
private theorem final_step (L : ℕ) (x : GMP.Input) :
    (Enumerate.front L).eval x = last.eval x ∨ ((Enumerate.front L).eval x).1.2 = false := by
  let m := (Screen.pairs.eval x).1
  let bounded : T Enumerate.TaskInput Bool := .idx .le (.snd .arg) (number L)
  let taut : T Enumerate.TaskInput Bool := .idx .le (.snd .arg) (.snd .arg)
  by_cases yes : m ≤ L
  · have accepted : bounded.eval (x,m) = taut.eval (x,m) :=
      Prod.ext ((decide_eq_true yes).trans (decide_eq_true (le_refl m)).symm) rfl
    dsimp only [bounded,taut,m] at accepted
    exact .inl (by simp only [Enumerate.front,last,Code.eval,join,accepted])
  have refused : (bounded.eval (x,m)).1 = false := decide_eq_false yes
  dsimp only [bounded,m] at refused
  right
  simp only [Enumerate.front,Code.eval,join,choose,refused,Bool.false_eq_true,ite_false]
  rfl

private def Preserves (fs gs : Checks) : Prop := ∀ x,
  Shortcut.probe fs x = Shortcut.probe gs x ∨ ∃ u, (Shortcut.probe fs x).1 = .inr u

private theorem final_probe (L : ℕ) : Preserves [Enumerate.front L] [last] := by
  intro x
  rcases final_step L x with same | miss
  · exact .inl (by simp only [Shortcut.probe,same])
  right
  simp only [Shortcut.probe,miss,Bool.false_eq_true,ite_false]
  exact ⟨_,rfl⟩

private theorem previous {fs gs : Checks} (f : Shortcut.Check) (h : Preserves fs gs) :
    Preserves (f :: fs) (f :: gs) := by
  intro x
  cases outcome : (f.eval x).1.2
  · rcases h (f.eval x).1.1.1 with same | ⟨u,miss⟩
    · exact .inl (by simp only [Shortcut.probe,outcome,Bool.false_eq_true,ite_false,same])
    exact .inr ⟨u,by simp only [Shortcut.probe,outcome,Bool.false_eq_true,ite_false,miss]⟩
  exact .inl (by simp only [Shortcut.probe,outcome,ite_true])

private theorem earlier (L : ℕ) (s : Saved) :
    inspect (Shortcut.tests L) s = inspect allTests s ∨
      ∃ u, (inspect (Shortcut.tests L) s).1 = .inr u := by
  have stages : Preserves (Shortcut.tests L) allTests :=
    previous _ (previous _ (previous _ (final_probe L)))
  rcases stages s.2 with same | ⟨u,miss⟩
  · exact .inl (by simp only [inspect,same])
  cases zero : (gate.eval s).1
  · exact .inr ⟨(s.1,u), by
      simp only [inspect,choose,zero,Bool.false_eq_true,ite_false,suspend,miss]⟩
  exact .inl (by simp only [inspect,choose,zero,ite_true])

private theorem join_same (r : Log Saved) (f g : Saved → Log Compact.Result)
    (h : f r.1 = g r.1) : join r f = join r g := by
  simp only [join,h]

/-- On every fixed hit, the two CLI columns agree on the output and
differ by only the stated block, including when the chosen cutoff changes. -/
theorem fixed_hit {n m : ℕ} (L : ℕ) (G : Instance (Fin n) (Fin m)) {a : Array Bool}
    (hit : (Compact.probe L (GMP.encode G)).1 = .inl a) :
    Insertion (before G) (added (G.retained.card-L)) (Adaptive.probe L (GMP.encode G))
      (Compact.probe L (GMP.encode G)) := by
  have h := probe_splice L G
  suffices stable : Compact.probe (chosen L G) (GMP.encode G) =
      Compact.probe L (GMP.encode G) by rwa [stable] at h
  unfold chosen
  split
  · change (inspect (Shortcut.tests L) (packed G)).1 = .inl a at hit
    rcases earlier L (packed G) with same | ⟨u,miss⟩
    · exact join_same (pack.eval (GMP.encode G)) (inspect (Shortcut.tests G.retained.card))
        (inspect (Shortcut.tests L)) ((all_eq G).symm.trans same.symm)
    rw [miss] at hit
    cases hit
  rfl

end GMP.Adaptive.Trace

/-!
# What the two CLI modes can return

The independent comparison computes a cutoff from the bit length of
the input volume. The scalar program uses repeated division. The two
tests agree, including at equality and with zero retained labels.
-/

namespace GMP.Adaptive.CLI

open Execution GMP.Adaptive.Trace

variable {n m : ℕ} (L : ℕ)

/-- Formula used by the independent checker after simplification. -/
def ceiling (L n m : ℕ) : ℕ := L + ((n+m+1).size-1)/2

theorem ceiling_iff (n m k : ℕ) :
    4^(k-L) ≤ n+m+1 ↔ k ≤ ceiling L n m := by
  have positive : 0 < (n+m+1).size := Nat.lt_size.mpr (by simp)
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← Nat.lt_size,ceiling]
  omega

/-- This condition is independent of the endpoints. -/
theorem enough {a : Array ℕ} (v : Endpoints.Valid n m a) (h : m ≤ ceiling L n m) :
    ∃! z : Log Shortcut.Answer, Certified L (Endpoints.graph v) (n,a) z := by
  apply complete L v
  apply (ceiling_iff L n m _).mpr
  have bound : (Endpoints.graph v).retained.card ≤ m := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (Endpoints.graph v).retained
  exact bound.trans h

/-- Every valid graph with the dimensions of the last comparison
fixture completes. The proof does not reduce the 1024 trials. -/
theorem ten {a : Array ℕ} (v : Endpoints.Valid 5 10 a) :
    ∃! z : Log Shortcut.Answer, Certified 8 (Endpoints.graph v) (5,a) z :=
  enough 8 v (by decide)

/-- One isolated vertex or one duplicate pair suffices to raise
the ceiling in the eleven-label boundary tests. -/
theorem boundary : ceiling 8 51 11 = 10 ∧ ceiling 8 52 11 = 11 ∧ ceiling 8 51 12 = 11 := by
  decide

private theorem sides {X Y : Type} (r : Sum X Y) :
    (∃ a, r = .inl a) ∨ (∃ b, r = .inr b) := by
  cases r with
  | inl a => exact .inl ⟨a,rfl⟩
  | inr b => exact .inr ⟨b,rfl⟩

/-- On a valid input the two displayed runs agree up to a single
measured insertion, or a former miss becomes a certified optimum.
The second case specifies the complete scalar execution. -/
theorem comparison {a : Array ℕ} (v : Endpoints.Valid n m a) :
    let H := Endpoints.graph v
    Insertion (before H) (added (H.retained.card-L)) (probe L (n,a))
        (Compact.probe L (n,a)) ∨
      ((∃ u, (Compact.probe L (n,a)).1 = .inr u) ∧ H.retained.card ≤ ceiling L n m ∧
       ∃! z : Log Shortcut.Answer, Certified L H (n,a) z) := by
  by_cases good : (Endpoints.graph v).retained.card ≤ ceiling L n m
  · rcases sides (Compact.probe L (n,a)).1 with ⟨bits,hit⟩ | miss
    · left
      rw [← Endpoints.roundtrip v] at hit ⊢
      exact fixed_hit L (Endpoints.graph v) hit
    exact .inr ⟨miss,good,complete L v ((ceiling_iff L n m _).mpr good)⟩
  have no : allowed (Endpoints.graph v) L = false :=
    decide_eq_false (fun pass => good ((ceiling_iff L n m _).mp pass))
  have h := probe_splice L (Endpoints.graph v)
  rw [Endpoints.roundtrip v] at h
  left
  simpa only [chosen,no,Bool.false_eq_true,ite_false] using h

end GMP.Adaptive.CLI

