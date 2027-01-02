import NR53.WideLabCartonBinding
import NR53.WideLabRequestSystem
import NR53.WideLabCartonLines
import NR53.WideLabDocketRead
import NR53.WideLabDocketModel
import NR53.WideLabInvocationLow

/-! The combined tape is synchronized with the upper leaf sockets and old branch boundaries. -/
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
variable {r₀ : Bool} {χ₁ τ₁ : Fin m → ℤ} {Q : FamilyOut F (Fin m)}
    {X₁ : Upper (Fin m)} {β : Spin.Structure (Fin m)}
open Branched.Rescan.Period Phys Reader Front
variable {x₂ : Cabinet F} {a₂ : Tables} {b₀ : Flip.Board F} {y₁ : Bound.Reentry F}
  {o₁ : Mem Bool × Ledger.Output F} {u₄ : Ids}
variable {b₂ : Carton F}

section
variable {root : Fin n → Fin n}

theorem Carton.unified
    (u : Binding b₂.raw r p e B j₁ γ base b₂.upper.source.tape b₂.tape Δ)
    (v : Agenda.Source b₂.orders B γ j₁ b₂.upper.source.tape b₂.tape base)
    (h : Shelves B C root ξ τ₀ P γ U₁ (orderTag n b₂.tape) base)
    (a : Synced e B D x₀ ρ π₁ (tones m r))
    (l : ∀ g, B.axis g = e (j₁ g))
    (x : Columns.Carries (orderTag m b₂.upper.source.tape) 0 x₀)
    (y : b₂.upper.source.count = x₀.nodes) :
    System b₂.raw b₂.orders r p e B j₁ γ base
      b₂.upper.source.tape b₂.tape Δ x₀ D ρ π₁ :=
  ⟨u,rfl,v,fun g => (h.stamp g).area,a,l,x,y⟩

theorem Carton.amended
    (v : System b₂.raw b₂.orders r p e B j₁ γ base
      b₂.upper.source.tape b₂.tape Δ x₀ D ρ π₁)
    (h : Closing b₂.desk e B D k σ H)
    (y : ∀ i : Fin m, b₂.mask i.val = true ↔ i ∈ Δ)
    (val : ∀ i : Fin n, b₂.prior i.val = ξ i)
    (hidden : ∀ i : Fin m, b₂.upper.hidden i.val = true ↔ i ∈ x₀.hidden)
    (vis : ∀ i : Fin m, i ∉ x₀.hidden → b₂.upper.source.table.2 i.val = π₁ i) :
    Amend b₂.notice b₂.orders r p e B j₁ γ base b₂.upper.source.tape b₂.tape Δ
      x₀ D ρ π₁ H k σ ξ := by
  refine ⟨v,h,rfl,rfl,?_,y,val,hidden,vis⟩
  change Lists b₂.mask m (enumerate b₂.mask b₂.dim)
  rw [show b₂.dim = m from v.width.symm]
  exact enumerate_spec ..

end

/-! Both endpoint tables carry the exact historical values required in later cofactor evaluations. -/
theorem Carton.summaries
    (v : System b₂.raw b₂.orders r p e B j₁ γ base
      b₂.upper.source.tape b₂.tape Δ x₀ D ρ π₁)
    (w : b₂.width = n)
    (c : Checked m b₂.upper.source.tape) (d : Checked n b₂.tape)
    (y : Refill.Fast.Good b₂.upper.source b₂.upper.ranges)
    (u : Collect.Balance.Uses n b₂.tape (Uncut.thin b₂.lib).2) :
    asRead b₂.notice b₂.raw.plan (readStubs b₂.above) (readStubs b₂.below)
      m n b₂.upper.source.tape b₂.tape := by
  apply System.asRead (n₀:=b₂.notice) v
  · have m₁ : b₂.dim = m := v.width.symm
    rw [← m₁] at c ⊢
    exact ReadEnd.packed (μ:=b₂.high) (high_accurate (w:=b₂.watch)
      (r:=r) v.inside.high y c)
  · have lo : Strata b₂.low n p := v.inside.low
    rw [← w] at u d lo ⊢
    exact ReadEnd.packed (μ:=b₂.low)
      (low_accurate (a₀:=(b₂.low,b₂.width)) lo rfl d u)

/-! The two computed cofactor calls are exactly those required to replay the simultaneous pivot. -/
section
variable {M : Form F (Fin m → F)} {s₂ : Fin m → ℤ} {χ₃ : Fin n → Bool}

set_option maxHeartbeats 750000 in
theorem Carton.certificate
    (v : Amend b₂.notice b₂.orders r p e B j₁ γ base b₂.upper.source.tape b₂.tape Δ
      x₀ D ρ π₁ H k σ ξ) (w : b₂.width = n)
    (c : Checked m b₂.upper.source.tape) (d : Checked n b₂.tape)
    (y : Refill.Fast.Good b₂.upper.source b₂.upper.ranges)
    (u : Collect.Balance.Uses n b₂.tape (Uncut.thin b₂.lib).2)
    (f : Flipped b₂.output e B D d₀ l₁ Z₀
      (contactForm B.sockets B U₁ D l₁ (Pad e H)) M s₂)
    (p₀ : Flip.Encodes b₂.board C χ₃)
    (r₁ : Spin.physical H₀ = C.submatrix e e)
    (r₂ : Rolled b₂.roll e B U₁ D l₁) (l : CutList l₁)
    (a : ∀ i, i ∈ Z₀ ↔ i ∈ Δ) :
    ∃ x y, Registered b₂.notice b₂.orders r p e B j₁ γ base
      b₂.upper.source.tape b₂.tape Δ x₀ D ρ π₁ H k σ ξ U₁ l₁ Z₀ H₀
      b₂.main b₂.ordinary x y := by
  have q := Carton.summaries (b₂:=b₂) v.maps w c d y u
  have k₁ := v.close.stored.link
  refine ⟨_,_,v,inquiries q r₂ (c₀:=b₂.main) (c₁:=b₂.ordinary) rfl rfl,
    contact_port k₁ (y₀:=b₂.mainRequest) f.contact,?_,c,d,l,a⟩
  have sz : b₂.dim = m := v.maps.width.symm
  unfold Carton.ordinary
  rw [sz]
  exact ordinary_port k₁ (y₀:=b₂.oldRequest) p₀ r₁ v.asked

end

end NR53.Wedge.Spin.Deferred.Ledger.Masks
