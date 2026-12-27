import WLMI.ThreadBits.RapidSetup
import WLMI.ThreadBits.SurveyJet

/-! # Simultaneous scaling of two stored dictionaries and both sets of probe vectors -/
noncomputable section
namespace WLMI.ThreadBits.RapidChecks
open WLMI.History WLMI.Rapid WLMI.Model WLMI.MM WLMI.Delay WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value Link)
open WLMI.PivotBits.Near (Advance)
open SparseChecks (InFrame)
open Pending (historyFee)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n r h l b a c N k j : ℕ}
    {J : Kit K r n N h k l} {A B : Mat K r n} {F : Shapes}

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open WLMI.PivotBits.Near (Stored Values)
open WLMI.Twin (vec same pair opt)
open Scanning (good_array good_empty good_real good_nat good_field good_bit good_some shadow)
variable {m : ℕ} {w : K} {z : Store K r n k m}

abbrev slot (S : Link K K) (r n : ℕ) : Link (Option (Item K r n)) (Option (Item K r n)) :=
  opt (pair same (pair same (pair S S)))

abbrev mat (S : Link K K) (n m : ℕ) := vec (Fin n) (vec (Fin m) S)

abbrev record (S : Link K K) (r n k m : ℕ) :=
  pair (pair (mat S r n) (pair (vec (Fin k) (slot S r n))
    (pair (pair (mat S r k) (mat S k n)) (pair (mat S k m) (mat S m k)))))
    (pair (same (A:=Fin k)) (same (A:=Fin m)))

abbrev parts (S : Link K K) (r n k : ℕ) :=
  pair (mat S r (r+k)) (mat S n (r+k))

theorem field {v : K} (h : C.g.short b (w * v)) : Scanning.Good C w b ((shadow C).repr v) := by
  simp only [shadow,Twin.base,Twin.includeScalar_self,good_field]
  exact h

theorem matrix {A : Tab K r n} (h : ∀ i j, C.g.short b (w * A i j)) :
    Scanning.Good C w b ((mat (shadow C) r n).repr A) :=
  good_array.mpr (fun i => good_array.mpr (fun j => field (h i j)))

theorem item (hz : ∀ u, Values z.1 u → C.g.short b (w*u)) (i : Fin k) :
    Scanning.Good C w b ((slot (shadow C) r n).repr (z.1.items i)) := by
  cases h : z.1.items i with
  | none => exact good_empty
  | some v =>
    obtain ⟨j,e,x,y⟩ := v
    exact good_some.mpr (good_nat.pair (good_nat.pair ((field (hz _ (.stored (.a i j e x y h)))).pair
      (field (hz _ (.stored (.b i j e x y h)))))))

theorem store (hz : ∀ u, Values z.1 u → C.g.short b (w*u)) :
    Scanning.Good C w b ((record (shadow C) r n k m).repr z) := by
  apply Scanning.Good.pair _ (good_nat.pair good_nat)
  apply Scanning.Good.pair (matrix (A:=z.1.A) (fun i j => hz _ (.stored (.base i j))))
  apply Scanning.Good.pair (good_array.mpr (item (z:=z) hz))
  exact ((matrix (A:=z.1.P₀) (fun i j => hz _ (.stored (.p₀ i j)))).pair
    (matrix (A:=z.1.Q₀) (fun i j => hz _ (.stored (.q₀ i j))))).pair
    ((matrix (A:=z.1.L) (fun i j => hz _ (.stored (.l i j)))).pair
      (matrix (A:=z.1.W) (fun i j => hz _ (.stored (.w i j)))))

theorem vectors (hw : C.g.short b w)
    (hz : ∀ u, Values z.1 u → C.g.short b (w*u)) :
    Scanning.Good C w b ((parts (shadow C) r n k).repr (Half.factor z.1)) := by
  apply Scanning.Good.pair
  · apply matrix (A:=(Half.factor z.1).1)
    intro i j
    dsimp only [Half.factor]
    unfold Half.join
    cases finSumFinEquiv.symm j with
    | inr v => exact hz _ (.u i v)
    | inl k =>
      dsimp only [Sum.elim]
      split
      · rw [mul_one]; exact hw
      · rw [mul_zero]; exact C.g.zero _
  · apply matrix (A:=(Half.factor z.1).2)
    intro i j
    dsimp only [Half.factor]
    unfold Half.join
    cases finSumFinEquiv.symm j with
    | inr v => exact hz _ (.stored (.q v i))
    | inl k => exact hz _ (.stored (.base k i))

end WLMI.ThreadBits.RapidChecks
end
