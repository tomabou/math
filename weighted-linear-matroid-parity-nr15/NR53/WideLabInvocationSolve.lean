import NR53.WideLabInvocationScan

/-! Assay cost is dominated by the tariff of its laminar odd-kernel instance. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q i : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut

variable {z : Sheet}

variable {a₀ : Raw}

open Agenda Pack

open Replace.Adaptive
variable {s : Script} {x y : Grid F}

variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Pack.Strip} {u : Mem ℕ} {δ : ℝ}

variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}

open Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}
  {u₀ u₁ : Assay F} {c₀ c₁ : Call F}

def Assay.Accepted (u : Assay F) := ∃ m n, ∃ e : Fin m ↪ Fin n, u.Ready e

theorem Assay.paid (P : ProductSpec F δ (fun n b => b ≤ n)) (h₀ : 2 < δ)
    (a : ι → Assay F) (v : ∀ i, (a i).Accepted)
    (h : ∀ i, (a i).batch.bill δ ≤ T i) :
    Paid F a (fun i => (a i).result) T := by
  have b (i) := ((a i).work_le h₀.le).trans (h i)
  have g (i) : (a i).query.1.Sound := by
    obtain ⟨_,_,_,w⟩ := v i
    exact w.sound
  have r := ((paid_query (F:=F) a).mono b).seq
    ((Grove.paid P h₀ (fun i => (a i).query) g).mono h)
  refine (Paid.input.pair r).seq
    ((paid_restrict (fun i => (a i,Grove.solve (a i).query))).mono (fun i => ?_))
  obtain ⟨_,_,_,p⟩ := v i
  refine le_trans ?_ (b i)
  unfold work
  exact mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr p.small) le_rfl) (by positivity)

end NR53.Wedge.Spin.Deferred.Ledger.Masks
