import NR15.Flag.BlockClipped
import NR15.Flag.OrderedGrow

/-! A full packet may be used when no heavy child is carried.
When arms do survive, only the residual output positions are read. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

namespace Shadow
open TF
variable {V : Type} [AddCommGroup V] [Module F V] {B : Wedge.Form F V}
  {E : (Fin N → F) →ₗ[F] V}
  {x y : Fin N → F} {l : H} {b r : ℤ}
local notation "P₀" => Drain.before R p h
local notation "Area" => zone F (grove R k)

variable [Fintype L] [DecidableEq F]
  {d : ↥(TF.Children z k) → Ledger F N L}
  {X : ∀ i, Fin (d i).n → Fin N → F}

variable (showing : ∀ i, Shows z.hubs (Drain.before R p h) s i.val (d i) (X i))
  {r₀ : Report d} {v : Revision r₀} {label : Fin r₀.seq.length → Finset L}
  (saved : Loaded R s p h P)
  (b₀ : (adjustedLedger z k (coords d) r₀.seq v.cols r₀.tint r₀.price label).Valid
      (Recover.restore z.split q z.boss P k) (R.hub k) p s)

open NR15.Flag.Numerical
variable {x₀ : Clipped F} {e : Cells d → ℕ} {inputs : Set (Cells d)}
    {φ : Dual F V} {m : Mem F}

structure Fitted (d : ↥(TF.Children z k) → Ledger F N L)
    (X : ∀ i, Fin (d i).n → Fin N → F)
    {r₀ : Report d} (v : Revision r₀)
    (e : Cells d → ℕ) (inputs : Set (Cells d)) (x₀ : Clipped F) : Prop where
  packet : Packet.Valid e inputs r₀.seq (source d X) x₀.1
  names : Function.Injective e
  upper : x₀.2.1 = p (R.hub k) + (h (R.hub k)).1
  price : ∀ i, x₀.2.2 i.val = r₀.price i
  len : Choice.keys x₀.1.1.2 ⊆ range r₀.seq.length
  same : ∀ i, i.val ∈ Choice.keys x₀.1.1.2 → v.cols i = emitted r₀.seq i

theorem Fitted.read (ok : Fitted d X v e inputs x₀) (work : Work d)
    (prem : ∀ j ∈ inputs, m (e j) = φ (E (live d X j)))
    (pivot : m x₀.1.2.2.1 = φ (E (axis F (R.hub k))))
    (i : Fin r₀.seq.length) (r : i.val ∈ Choice.keys x₀.1.1.2) :
    Query.run (Clipped.query x₀) m (x₀.1.2.2.2 i.val) =
      φ ((E.comp (back z)) (grow X v i)) := by
  obtain ⟨a,n⟩ := work.endpt
  have h := TF.free work.stars work.saturated n r₀.normal r₀.length
  rw [Clipped.at_index (x:=x₀) ok.packet ok.names h ok.len
    (f:=φ ∘ E ∘ live d X) prem i.isLt r,compute,compute_correction,
    ok.price,ok.upper,ok.same i r,pivot]
  rfl

end Shadow
end NR15.Flag.Ordered
