import NR15.Flag.LaceHold
/-! All immutable inputs to a step can be justified without
revisiting the preceding layers of its interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Lace
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Aux.Sluice NR15.Flag.Aux.Crossing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {d : Mem (Event F)}

variable {N K : ℕ} {s : Fin N → ℤ} {c : Bool}
    {D : Mem (Sluice.Entry F)} {uid : Fin N → ℕ} {Z : ℕ → Beam.Surface F N}
    {J : ℕ → Fin N} {Ψ : ℕ → Module.Dual F (Fin N → F)} {x : Source F}

open Ordered


variable {a b : Fin N} {M : Mem ℕ} {g : Pale.Batch.Fix F}
    {X Y : ℕ → Beam.Surface F N}

abbrev Dual (F : Type) [Field F] (N : ℕ) := Module.Dual F (Fin N → F)
inductive Alias (uid : Fin N → ℕ) (D : Mem (Sluice.Entry F)) (J : ℕ → Fin N)
    (X : ℕ → Beam.Surface F N) (o : ℕ) (x : Source F)
    (t i : ℕ) (a : Fin N) : Prop where
  | direct (h : writes x i (relayAt F (uid a))) (w : t ≠ o → a ∉ (X t).dom)
  | recent (h : o < t) (e : a = J (t-1))
    (v : i = (D (t-1)).2.2.1) (w : i ∉ Tile.names x.2.1)

namespace View
variable (y : View s uid n D (Beam.fill Y (X n) n) J o K r x Ψ)
    (series : Beam.Series s uid n D X Y J)
    (q : j ∈ Tile.names (cols x.1.1))
local notation "φ" => Beam.probe s (Prod.fst (Prod.snd (Prod.fst x))) (Ψ j)
local notation "prepared₀" => (setup (page x) j)

include y series q
theorem read_alias (l : sub o x t) (p : Alias uid D J X o x t i a)
    (e : a ∈ (Y t).dom) (c₀ : Beam.want s x.1.2.1 a) :
    prepared₀ i = φ ((Y t).atRow a) := by
  rcases p with ⟨p,w⟩|⟨h,rfl,rfl,w⟩
  · exact y.wake series q l p e w c₀
  cases t with
  | zero => omega
  | succ t => exact y.reuse series q l (Nat.le_of_lt_succ h) w

theorem read_pair (l : sub o x t) (p : writes x i (pair M (D t) g))
    (s₀ : M g.2.1 = uid a) (s₁ : M g.2.2 = uid b)
    (pa : a ∈ (Y t).dom) (wa : a ∉ (X t).dom) (ca : Beam.want s x.1.2.1 a)
    (pb : b ∈ (Y t).dom) (wb : b ∉ (X t).dom) (cb : Beam.want s x.1.2.1 b) :
    prepared₀ i = φ (g.1.1 • (X (t+1)).atRow b - g.1.2 • (X (t+1)).atRow a) := by
  obtain ⟨u,h⟩ := l
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le u
  exact y.paired series (t:=l) (by omega) q p.1 p.2 s₀ s₁ pa wa ca pb wb cb

end View
end NR15.Flag.Aux.Lace
