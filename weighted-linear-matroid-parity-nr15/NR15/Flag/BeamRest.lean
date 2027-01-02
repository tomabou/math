import NR15.Flag.BeamSeries
/-! Only the previous pivot can be a non-dormant physical input
of the next phase. Its current value is the preceding pin. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Beam
open NR53 NR53.Wedge Module NR15.Run NR15.Flag.Ordered
open NR15.Flag.Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {s : Fin N → ℤ} {i j k : Fin N} {u v : ℤ} {T : Set (Fin N)}
    {A B : Fin N → F} {c : Bool}
    {uid : Fin N → ℕ} {row : Ids}
    {φ : Dual F (Fin N → F)}

variable {n t k₀ m o : ℕ} {D : Mem (Sluice.Entry F)}
    {X Y Z : ℕ → Surface F N} {J : ℕ → Fin N}


namespace Series
variable (b : Series s uid n D X Y J)
local notation "Z₀" => (fill Y (X n) n)
include b

theorem early (u : o ≤ t) (l : t ≤ n) (w : i ∉ (X t).dom) :
    (Z₀ o).atRow i = (Z₀ t).atRow i := by
  induction t,u using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    have g := b.phase t l
    have k : i ∉ (Y t).dom := by rw [g.dom]; exact w
    have h : i ∉ (X t).dom := mt (@(b.nested _ l).1 i) k
    rw [ih (by omega) h,fill_step l]
    exact ite_eq_right k

theorem dormant (u : o ≤ t) (l : t < n) (w : i ∉ (X t).dom) (v : i ∈ (Y t).dom) :
    (Z₀ o).atRow i = (Y t).atRow i :=
  (b.early u l.le w).trans ((b.source l).2 i v).2.symm

theorem unchanged (l : t < n) :
    (Z₀ (t+1)).atRow (J t) = (Z₀ t).atRow (J t) := by
  have g := b.full.phase t l
  rw [g.value _ g.hub,g.diagonal,zero_smul,sub_zero]

theorem offered (l : t+1 < n) :
    (Y (t+1)).atRow (J t) = (Z₀ t).atRow (J t) := by
  have a := b.phase t (Nat.lt_of_succ_lt l)
  have c := (b.nested _ l).1 (show J t ∈ (X (t+1)).dom from a.dom ▸ a.hub)
  exact ((b.source l).2 _ c).2.trans (b.unchanged (Nat.lt_of_succ_lt l))

end Series
end NR15.Flag.Aux.Beam

