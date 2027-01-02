import NR53.WideLabInvocationSolve

/-! Read only the last masks of intervals when building the physical solver inputs. -/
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

theorem paid_endings (a : ι → Table × Grid Bool) (h : Budget T)
    (u : ∀ i, ((a i).1.1:ℝ) ≤ T i) :
    Paid F a (fun i => endings (a i).1 (a i).2) T := by
  let x := Fixed.var (F:=F) (X:=Table × Grid Bool)
  let y := Fixed.var (F:=F) (X:=(Table × Grid Bool) × ℕ)
  let p := (y.fst.fst.snd.get (y.snd.inc (.num 1))).snd.dec (.num 1)
  exact x.fst.fst.payTab (Fixed.bit false).empty (y.fst.snd.get p) a h u

theorem Call.paid_assay (a : ι → Call F × Sheet) (h : Budget T)
    (u : ∀ i, charge (a i).2 ≤ T i) :
    Paid F a (fun i => (a i).1.assay (a i).2) T := by
  have v (i) : ((a i).2.plan.1:ℝ) ≤ T i := by
    refine le_trans ?_ (u i)
    unfold charge
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right zero_le_one)
  have e := Paid.input (F:=F) (a:=a) (T:=T)
  have d := e.snd.snd.fst
  have g := e.snd.seq ((paid_masks (F:=F) _).mono u)
  have l := (d.pair g).seq (paid_endings _ h v)
  exact (d.fst.pair (e.snd.fst.snd.pair e.fst.fst.fst)).pair
    ((l.pair e.fst.fst.snd).pair e.fst.snd)

/-! Dispatch the two sets of replies using the per-slot selector. -/
abbrev Duo (F : Type) := Sheet × Mem Bool × Call F × Call F

theorem paid_mix (a : ι → (Table × Mem Bool) × Grid F × Grid F)
    (h : Budget T) (u : ∀ i, ((a i).1.1.1:ℝ) ≤ T i) :
    Paid F a (fun i => mix (a i).1.2 (a i).1.1 (a i).2.1 (a i).2.2) T := by
  let X := (Table × Mem Bool) × Grid F × Grid F
  let x := Fixed.var (F:=F) (X:=X)
  let y := Fixed.var (F:=F) (X:=X × ℕ)
  let p := (y.fst.fst.fst.snd.get (y.snd.inc (.num 1))).snd.dec (.num 1)
  exact x.fst.fst.fst.payTab (Fixed.lit 0).empty ((y.fst.fst.snd.get p).branch
    (y.fst.snd.fst.get y.snd) (y.fst.snd.snd.get y.snd)) a h u

def Duo.output (a : Duo F) := invoke a.1 a.2.1 a.2.2.1 a.2.2.2

def Duo.Fits (a : Duo F) (δ t : ℝ) :=
  charge a.1 ≤ t ∧
    (a.2.2.1.assay a.1).Accepted ∧ (a.2.2.2.assay a.1).Accepted ∧
    (a.2.2.1.assay a.1).batch.bill δ ≤ t ∧ (a.2.2.2.assay a.1).batch.bill δ ≤ t

end NR53.Wedge.Spin.Deferred.Ledger.Masks
