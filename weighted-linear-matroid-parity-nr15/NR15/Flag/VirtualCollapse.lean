import NR15.Flag.VirtualBands
import NR15.Tier.YaChain
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Stretch
open NR53.Postorder.Split NR53.Contacts.Remap
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m i j k l o t d : ℕ}
  {σ : Mem ℕ} {D : Table}
local notation "at₀" => NR53.Postorder.Split.cut


open NR15.Filtered
variable {A : Type*} [Monoid A] {u v : ℕ → A} {f : Mem ℕ} {P Q : ℕ → Prop}

theorem Mapped.collapse (x : Mapped n m f)
    (p : ∀ i < n, v (f i) = u i) (d : ∀ i < n, Q (f i) ↔ P i)
    (g : ∀ j < m, (∀ i < n, f i ≠ j) → v j = 1) :
    NR15.Filtered.chain v Q m = NR15.Filtered.chain u P n := by
  have y (t : ℕ) (a : t ≤ m) (l : ℕ) (b : l ≤ n)
      (e : ∀ i < n, f i < t ↔ i < l) :
      NR15.Filtered.chain v Q t = NR15.Filtered.chain u P l := by
    induction t generalizing l with
    | zero =>
      have : l = 0 := by
        by_contra z
        have := (e 0 (by omega)).mpr (by omega)
        omega
      rw [this];rfl
    | succ t ih =>
      by_cases w : ∃ i < n, f i = t
      · obtain ⟨i,r,rfl⟩ := w
        have ec : i < l := (e i r).mp (Nat.lt_succ_self _)
        have h : l = i + 1 := by
          by_contra h
          have := (e (i+1) (by omega)).mpr (by omega)
          have := x.asc i (i+1) (by omega) (by omega)
          omega
        subst l
        have ei (j) (hj : j < n) : f j < f i ↔ j < i :=
          ⟨x.before hj r,fun h => x.asc j i h r⟩
        rw [NR15.Filtered.chain,NR15.Filtered.chain,ih (by omega) i r.le ei,p i r]
        simp only [d i r]
      have u₀ : ∀ i < n, f i ≠ t := fun i p b => w ⟨i,p,b⟩
      have ei (j) (hj : j < n) : f j < t ↔ j < l := by
        have := u₀ j hj
        rw [← e j hj]
        omega
      rw [NR15.Filtered.chain,ih (by omega) l b ei,g _ a u₀,ite_self,mul_one]
  exact y m le_rfl n le_rfl (fun _ h => iff_of_true (x.inside _ h) h)

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Stretch

