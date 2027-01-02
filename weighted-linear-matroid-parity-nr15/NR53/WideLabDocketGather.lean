import NR53.WideLabDocketRead
import NR53.WideLabPostPlanPay
import NR53.WideLabTicketCost

/-! Pay the two endpoint-row grids by current-width rectangular tabulations. -/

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

variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {z₂ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F n} {π₁ : Fin m → ℤ}
open Columns

variable {γ : V → Spin.Structure (Fin n)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}

variable {g₁ g₂ : V} {h₁ : ℕ}

open Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}

variable {u₀ u₁ : Assay F} {Λ : Set (Fin m)} {Z₁ : List (Fin n)}
  {A₁ : Form F (Fin n → F)} {f₁ : Module.Dual F (Fin n → F)}

variable {v₀ v₁ : Extension F}

variable {c₀ c₁ : Call F} {ε : Fin m ↪ Fin t}

open Circuit
variable {l₀ l₁ : List V} {Z₀ : List (Fin m)}
  {H H₀ : Form F (Fin m → F)} {G : Form F (Fin (Ledger.span n) → F)}
  {U₁ : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f₀ : Module.Dual F (Fin m → F)}

variable {w₁ d₁ t₁ : ℤ}

open Branched
variable {d₀ : Desk F} {a₁ : Agenda.Plan} {σ : Fin m → Bool}
  {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Recover.Tagged F (Fin n) (Fin p₁)}
  {Γ : V → Spin.Structure (Fin m)} {δ₀ : V → Act F m}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}

variable {n₀ : Notice F}

open Postorder.Split.Pages

variable {u₂ u₃ : Stubs F}

variable {rol : ℕ → Grid F → Grid F}
  {A₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {C : Matrix (Fin n) (Fin n) F}

abbrev Intake (F : Type) := (Notice F × Table) × Stubs F × Stubs F

set_option maxHeartbeats 700000 in
theorem paid_gathered (a : ι → Intake F) (h : Budget T)
    (b : ∀ i, ((a i).1.2.1:ℝ) ≤ T i ∧ ((a i).1.1.raw.span:ℝ) ≤ T i ∧
      ((a i).1.2.1:ℝ)*(a i).1.1.raw.span ≤ T i) :
    Paid F a (fun i => gathered (a i).1.1 (a i).1.2 (a i).2.1 (a i).2.2) T := by
  let y := Fixed.var (F:=F) (X:=Intake F)
  let z := Fixed.var (F:=F) (X:=(Intake F × ℕ) × ℕ)
  let n := z.fst.fst.fst.fst
  let d := n.fst.fst.snd
  let w := n.fst.fst.fst
  let g := w.fst.fst
  let l := z.fst.fst.snd
  let k := ((z.fst.fst.fst.snd.snd.get (z.fst.snd.inc (.num 1))).snd.dec (.num 1))
  let r := g.snd.snd.get k
  let old := w.snd.snd.get z.snd
  let m := (l.fst.fst.get (l.fst.snd.get r)).get z.snd
  let b₀ := Notice.fixed_boss n k
  let j := Desk.fixed_now d b₀
  let p := (r.lt g.fst.fst).branch m ((old.eq j).by_test (.lit 1) (.lit 0))
  let q := (l.snd.fst.get (l.snd.snd.get (r.dec g.fst.fst))).get old
  let x₁ := y.fst.snd.fst
  let x₂ := y.fst.fst.fst.fst.fst.fst.snd
  exact (x₁.payRect x₂ p a h b).pair (x₁.payRect x₂ q a h b)

def readStubs (u : Pack.History F) : Stubs F :=
  (u.2.2,assign u.2.1 u.1.1.count)

theorem pay_readStubs (a : ι → Pack.History F) (h : Budget T)
    (q : ∀ i, ((a i).1.1.count:ℝ) ≤ T i) :
    Paid F a (fun i => readStubs (a i)) T := by
  let r := Fixed.var (F:=F) (X:=Pack.History F)
  let v := ((r.fst.fst.fst.fst.pair r.fst.snd).pair
    (r.snd.fst.pair (Fixed.num 0).empty.empty))
  exact Paid.input.snd.snd.pair ((v.paid a h).seq (Script.paid_assign _ h q))

end NR53.Wedge.Spin.Deferred.Ledger.Masks
