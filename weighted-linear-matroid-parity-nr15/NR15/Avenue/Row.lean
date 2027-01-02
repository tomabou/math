import NR15.Avenue.Parallel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Avenue

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}


variable (h : Route κ b ρ i 0 κ.count f)
include h

theorem linked (y : d+1 < high b i) :
    f (d+1) < f d ∧ Height.Edge κ (f (d+1)) (f d) := by
  have r := h.gap (d+1) y
  simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at r
  have e := h.stamp _ y
  have z := h.stamp d (by omega)
  exact ⟨r.1,i,(e.2.2.area _).mpr ⟨rfl,y.le,rfl⟩,r.1,z.2.1,
    (z.2.2.area _).mpr ⟨rfl,(Nat.le_of_lt y).trans' (Nat.le_succ _),rfl⟩,
    fun k u v => r.2 k u v⟩

theorem order (e : l < d) (y : d < high b i) : f d < f l := by
  induction d with
  | zero => omega
  | succ d ih =>
    have k := (linked h y).1
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with s|s
    · exact s.symm ▸ k
    exact k.trans (ih s (by omega))

theorem unique (e : l < high b i) (v : d < high b i)
    (r₀ : f l = f d) : l = d := by
  rcases lt_trichotomy l d with y|y|y
  · exact ((order h y v).ne r₀.symm).elim
  · exact y
  exact ((order h y e).ne r₀).elim

theorem offset (v : Sums b) (y : d+1 < high b i) :
    depot b d i = depot b (d+1) i + Height.lengthAt κ (f (d+1)) := by
  rw [(h.stamp _ y).2.2.time]
  exact (cell_base (π:=ρ) v y).1

theorem support (v : Aligned b) (y : d < high b i) (j : Fin n) :
    κ.zone (f d) j ↔ j ∈ zone b d i := by
  rw [(h.stamp _ y).2.2.area]
  exact ⟨fun e => e.2,fun e => ⟨v.agree e.1 y.le e.2,e⟩⟩


end NR15.Avenue
