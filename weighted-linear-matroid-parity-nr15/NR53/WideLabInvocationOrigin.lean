import NR53.WideLabInvocationLow

/-! Assemble the ordinary-form call after enumerating the indicated old rows. -/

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

variable {r₀ : Links} {y₀ : Flip.Request F} {board : Flip.Board F}
  {G : Form F (Fin (Ledger.span n) → F)} {H : Form F (Fin m → F)}
  {l₁ : List V} {χ₁ : Fin n → Bool} {χ₂ : Fin (Ledger.span n) → Bool}
  {C : Matrix (Fin n) (Fin n) F}

theorem paid_ordinary (a : ι → ℕ × Links × Flip.Request F × Grid F) (v : Budget T)
    (k : ∀ i, (sourceRows (a i).1 (a i).2.1 (a i).2.2.1).cost ≤ T i) :
    Paid F a (fun i => ordinaryCall (a i).1 (a i).2.1 (a i).2.2.1 (a i).2.2.2) T := by
  have e := Paid.input (F:=F) (a:=a) (T:=T)
  have t := e.snd.snd.fst
  have u (i) : ((a i).1:ℝ) ≤ T i := (work_grid _ _).2.1.trans (k i)
  have m := ((e.fst.pair e.snd.fst.snd.fst).pair t).seq ((Raster.paid _).mono k)
  have p := Fixed.left.payTab (Fixed.num 0) Fixed.right a v u (F:=F)
  exact (e.fst.pair (p.pair p)).pair (t.snd.pair (m.pair e.snd.snd.snd))

end NR53.Wedge.Spin.Deferred.Ledger.Masks
