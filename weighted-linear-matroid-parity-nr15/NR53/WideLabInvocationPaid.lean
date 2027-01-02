import NR53.WideLabInvocationBlend

/-! End-to-end charge for the mixed batched replies. -/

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

theorem Duo.paid (P : ProductSpec F δ (fun n b => b ≤ n)) (h₀ : 2 < δ)
    (a : ι → Duo F) (v : ∀ i, (a i).Fits δ (T i)) :
    Paid F a (fun i => (a i).output) T := by
  have b : Budget T := fun i => (charge_pos _).trans (v i).1
  have c (i) : ((a i).1.plan.1:ℝ) ≤ T i := by
    have g := (v i).1
    unfold charge at g
    linarith [show (0:ℝ) ≤ (a i).1.count+(a i).1.total by positivity]
  have e := Paid.input (F:=F) (a:=a) (T:=T)
  have p := (e.snd.snd.fst.pair e.fst).seq (Call.paid_assay _ b (fun i => (v i).1))
  have q := (e.snd.snd.snd.pair e.fst).seq (Call.paid_assay _ b (fun i => (v i).1))
  have u := p.seq (Assay.paid P h₀ _ (fun i => (v i).2.1) (fun i => (v i).2.2.2.1))
  have w := q.seq (Assay.paid P h₀ _ (fun i => (v i).2.2.1) (fun i => (v i).2.2.2.2))
  exact ((e.fst.snd.fst.pair e.snd.fst).pair (u.pair w)).seq (paid_mix _ b c)

end NR53.Wedge.Spin.Deferred.Ledger.Masks
