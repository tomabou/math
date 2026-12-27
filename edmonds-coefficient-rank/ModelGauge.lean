import ModelIndex
import Mathlib.Data.Nat.Size
import Mathlib.Data.Matrix.Basic

/-!
# Bit lengths of counters nested in structured values

A gauge bounds only natural counters. Scalar bit lengths are measured
independently by the scalar backend. The product, option and array rules
require the same bound at each component.
-/

set_option autoImplicit false
namespace BoundedRank

structure Gauge (X : Type) where
  fits : X → ℕ → Prop
  mono : ∀ {x b c}, fits x b → b ≤ c → fits x c

namespace Gauge
variable {X Y ι κ : Type}

def blank : Gauge X := ⟨fun _ _ => True, fun _ _ => trivial⟩

def nat : Gauge ℕ := ⟨fun x b => x.size ≤ b, fun h e => h.trans e⟩

def fin (n : ℕ) : Gauge (Fin n) := ⟨fun x b => x.val.size ≤ b, fun h e => h.trans e⟩

def prod (g : Gauge X) (h : Gauge Y) : Gauge (X × Y) :=
  ⟨fun x b => g.fits x.1 b ∧ h.fits x.2 b, fun hx e => ⟨g.mono hx.1 e,h.mono hx.2 e⟩⟩

def opt (g : Gauge X) : Gauge (Option X) where
  fits x b := ∀ v, x = some v → g.fits v b
  mono h e v l := g.mono (h v l) e

def tab (g : Gauge X) : Gauge (ι → X) :=
  ⟨fun x b => ∀ i, g.fits (x i) b, fun hx e i => g.mono (hx i) e⟩

def mat (g : Gauge X) : Gauge (Matrix ι κ X) :=
  ⟨fun x b => ∀ i j, g.fits (x i j) b, fun hx e i j => g.mono (hx i j) e⟩

end Gauge

namespace Layout
variable {ι : Type}

def gauge : {ι : Type} → Layout ι → Gauge ι
  | _, .fin n => .fin n
  | _, .prod l r => .prod l.gauge r.gauge
  | _, .opt l => l.gauge.opt

def bits : {ι : Type} → Layout ι → ι → ℕ
  | _, .fin _, i => i.val.size
  | _, .prod l r, i => max (l.bits i.1) (r.bits i.2)
  | _, .opt _, none => 0
  | _, .opt l, some i => l.bits i

theorem bits_iff (l : Layout ι) (i : ι) (b : ℕ) :
    l.gauge.fits i b ↔ l.bits i ≤ b := by
  induction l with
  | fin n => rfl
  | prod l r hl hr =>
    exact (and_congr (hl i.1) (hr i.2)).trans max_le_iff.symm
  | opt l hl =>
    cases i <;> simp [gauge,Gauge.opt,bits,hl]

theorem size_le_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self)

theorem fits_enum (l : Layout ι) (i : ι) : l.gauge.fits i l.enum.length := by
  induction l with
  | fin n =>
    change i.val.size ≤ (List.finRange n).length
    rw [List.length_finRange]
    exact (size_le_self _).trans i.isLt.le
  | prod l r hl hr =>
    have pl := List.length_pos_of_mem (l.mem i.1)
    have pr := List.length_pos_of_mem (r.mem i.2)
    rw [enum,List.length_product]
    exact ⟨l.gauge.mono (hl _) (Nat.le_mul_of_pos_right _ pr),
           r.gauge.mono (hr _) (Nat.le_mul_of_pos_left _ pl)⟩
  | opt l hl =>
    intro v e
    subst i
    rw [enum,List.length_cons,List.length_map]
    exact l.gauge.mono (hl _) (Nat.le_succ _)

end Layout

abbrev Index.gauge (ι : Type) [Index ι] := Layout.gauge (layout (ι := ι))
abbrev Index.bits {ι : Type} [Index ι] (i : ι) := Layout.bits layout i

end BoundedRank
