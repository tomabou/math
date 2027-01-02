import NR15.Tier.UtMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

namespace Intake
variable {w : Buffer F} {h : ℕ}

structure Admits (n d h : ℕ) (z : Cabinet F) (τ : Account n) (X X₀ H₀ L : Set (Fin n)) :
    Prop where
  size : (Repair.printed z).1 = (n,d)
  bound : d ≤ n
  proper : Proper n z
  sub : X ⊆ X₀
  real : ∀ i ∈ X, i ∉ H₀
  hidden : ∀ i ∈ L, i ∉ X
  rise : ∀ i, leafPrice n z i ≤ τ.base i ∧ τ.base i ≤ leafPrice n z i + 8
  small : ∀ i ∈ X, (Bands.rows (rowBits n d) {j | currentPin n z j = currentPin n z i}).card ≤ h

def prepared (n d h : ℕ) (z : Cabinet F) (μ : Mem Bool) (w : Buffer F) :=
  submission n d h z μ (book n d z μ w) (tickets n μ w) w.1.2.2 (fares n z μ w)

theorem brief (h₀ : Admits n d h z τ X X₀ H₀ L) : SmallAll z (book n d z μ w) X h := by
  intro i t
  change (Bands.rows (Bands.colors n (Retie.lit n d)) _).card ≤ _
  rw [Retie.lit_bits]
  exact h₀.small i t

theorem Stored.early (a : Stored w d z τ φ g X J) (s : Marked X μ) (t : i ∈ X) :
    (book n d z μ w).2 i.val = leafPrice n z i := by
  rw [book]
  dsimp only
  rw [prior,tab_in _ _ i.isLt,ite_eq_left ((s i).mpr t),a.previous]

theorem Stored.late (a : Stored w d z τ φ g X J) (s : Marked X μ) (t : i ∈ X) :
    fares n z μ w i.val = τ.base i := by
  rw [fares,tab_in _ _ i.isLt,ite_eq_left ((s i).mpr t),a.next]

theorem idle (s : Marked X μ) (t : i ∉ X) :
    (book n d z μ w).2 i.val = evalAt n z.1.1.1.2 i ∧
    fares n z μ w i.val = (book n d z μ w).2 i.val := by
  dsimp only [book]
  rw [prior,fares,tab_in _ _ i.isLt,tab_in _ _ i.isLt,ite_eq_right (mt (s i).mp t),
    ite_eq_right (mt (s i).mp t),evalAt]
  exact ⟨rfl,rfl⟩

theorem Stored.lot (a : Stored w d z τ φ (currentPin n z) X J)
    (h₀ : Admits n d h z τ X X₀ H₀ L) (s : Marked X μ)
    (u : Under m τ φ X₀ H₀ (rowBits n d)) (r : Region X τ.root φ (currentPin n z))
    (b : Alt J) (c : Graded J (rowBits n d) Bool.not) :
    LotInput n d h z μ (book n d z μ w) (tickets n μ w) w.1.2.2 (fares n z μ w)
      X τ.root φ J (ambient X (currentPin n z) J) := by
  refine ⟨h₀.size,h₀.bound,h₀.proper,r,s,?_,a.mates,?_,fun _ t => (a.early s t).symm,
    ?_,fun _ t => idle s t,a.board s h₀.proper b c,fun _ x _ y e => in_ambient x y e,?_,?_⟩
  · intro i t
    rw [tickets,tab_in _ _ i.isLt,ite_eq_left ((s i).mpr t),a.names i t]
  · intro i _
    unfold tones signs
    rw [u.color]
  · intro i t
    rw [a.late s t,a.late s (r.both _ t)]
    exact (u.fiber (h₀.sub t) (h₀.real i t)).2.2.2
  · intro i
    by_cases t : i ∈ X
    · rw [a.early s t,a.late s t]
      exact h₀.rise _
    rw [(idle (z:=z) (d:=d) (w:=w) s t).2]
    omega
  intro i e
  exact brief h₀ i (Classical.byContradiction fun t => e (idle s t).2.symm)

end Intake
end NR53.Repair.Actual.Middle.Veil
