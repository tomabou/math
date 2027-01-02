import NR15.Root.MdFolio
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o q i : ℕ} {p r : Mem Bool} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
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
open NR53.Nested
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


open Phys Reader

open Phys.Reader.Collect.Balance
variable {M₁ N₁ : Mem (Front.Pile F)} {b₂ : Folio F} {b₀ : Flip.Board F}
  {o₂ : Ledger.Output F} {rol : ℕ → Grid F → Grid F}

theorem accurate {a₄ : Pack.Board} (g : Layers a₄.1 a₄.span r) (p : Pegged a₄.1 ω)
    (c : Checked a₄.span ω) (v : Uses a₄.span ω M₁) :
    Accurate (lowHistory a₄ M₁) ω 0 :=
  ⟨g.ranges,p,fun _ h i => g.ranges.history p c (g.ranges.probes p c v) h i⟩

namespace Folio
variable (b : Folio F) (M N : Mem (Front.Pile F))
def above := Pack.lowHistory (b.high,b.dim) M
def below := Pack.lowHistory (b.low,b.width) N
def probes := gathered b.notice b.raw.plan (readStubs (b.above M)) (readStubs (b.below N))
def mainRequest (o : Ledger.Output F) : Flip.Request F := (o.1,o.2.1)
def oldRequest (y : Flip.Board F) : Flip.Request F := (y,b.mask)
def main (o : Ledger.Output F) (rol : ℕ → Grid F → Grid F) :=
  contactCall b.desk.log.route (mainRequest o) (rol b.raw.plan.1 (b.probes M N).1)
def ordinary (y : Flip.Board F) :=
  ordinaryCall b.dim b.desk.log.route (b.oldRequest y) (b.probes M N).2
def vectors (y : Flip.Board F) (o : Ledger.Output F) (rol : ℕ → Grid F → Grid F) :=
  invoke b.notice.script.1 b.notice.choices (b.main M N o rol) (b.ordinary M N y)
end Folio

theorem Folio.summaries
    (v : Draft b₂.raw b₂.orders r p e B j₁ γ base
      b₂.upper b₂.tape Δ x₀ D ρ π₁)
    (w : b₂.width = n)
    (c : Checked m b₂.upper) (d : Checked n b₂.tape)
    (y : Uses m b₂.upper M₁)
    (u : Uses n b₂.tape N₁) :
    asRead b₂.notice b₂.raw.plan (readStubs (b₂.above M₁)) (readStubs (b₂.below N₁))
      m n b₂.upper b₂.tape := by
  apply Draft.asRead (n₀:=b₂.notice) v
  · have hi := v.mapped
    have m₁ : b₂.dim = m := v.width.symm
    rw [← m₁] at c y hi ⊢
    exact ReadEnd.packed (μ:=b₂.high)
      (accurate (a₄:=(b₂.high,b₂.dim)) hi rfl c y)
  · have lo : Layers b₂.low n p := v.inside.low
    rw [← w] at u d lo ⊢
    exact ReadEnd.packed (μ:=b₂.low)
      (accurate (a₄:=(b₂.low,b₂.width)) lo rfl d u)

section
variable {C : Matrix (Fin n) (Fin n) F} {M : Form F (Fin m → F)} {s₂ : Fin m → ℤ} {χ₃ : Fin n → Bool}

set_option maxHeartbeats 750000 in
theorem Folio.certificate
    (v : InputRules b₂.notice b₂.orders r p e B j₁ γ base b₂.upper b₂.tape Δ
      x₀ D ρ π₁ H k σ ξ) (w : b₂.width = n)
    (c : Checked m b₂.upper) (d : Checked n b₂.tape)
    (y : Uses m b₂.upper M₁)
    (u : Uses n b₂.tape N₁)
    (f : Flipped o₂ e B D d₀ l₁ Z₀
      (contactForm B.sockets B U₁ D l₁ (Pad e H)) M s₂)
    (p₀ : Flip.Encodes b₀ C χ₃)
    (r₁ : Spin.physical H₀ = C.submatrix e e)
    (r₂ : Rolled rol e B U₁ D l₁) (l : CutList l₁)
    (a : ∀ i, i ∈ Z₀ ↔ i ∈ Δ) :
    ∃ x y, Detailed b₂.notice b₂.orders r p e B j₁ γ base
      b₂.upper b₂.tape Δ x₀ D ρ π₁ H k σ ξ U₁ l₁ Z₀ H₀
      (b₂.main M₁ N₁ o₂ rol) (b₂.ordinary M₁ N₁ b₀) x y := by
  have q := Folio.summaries (b₂:=b₂) v.maps w c d y u
  have k₁ := v.close.stored.link
  refine ⟨_,_,v,inquiries q r₂ (c₀:=(b₂.main M₁ N₁ o₂ rol)) (c₁:=(b₂.ordinary M₁ N₁ b₀)) rfl rfl,
    contact_port k₁ (y₀:=(Folio.mainRequest o₂)) f.contact,?_,c,d,l,a⟩
  have sz : b₂.dim = m := v.maps.width.symm
  unfold Folio.ordinary
  rw [sz]
  exact ordinary_port k₁ (y₀:=(b₂.oldRequest b₀)) p₀ r₁ v.asked

end

end NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
