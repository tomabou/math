import NR53.WideLabLedgerSeed
import NR53.WideLabLedgerCrop

/-! The history records precisely those sparse updates made under a positive visible length. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids} {flags : Mem Bool}
  {Y X : Type} {J : Type*} {T : J → ℝ}
variable {d : Patch F} {z : Palette} {y : Leaf F} {p₀ : Mem ℤ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}

inductive Path (L : Set (Fin n)) (p s : Fin n → ℤ) (a : Fin n) : Act F n → Prop
  | initial (u : a ∈ L) : Path L p s a (init F a)
  | step {d : Act F n} {b : Fin n} {l : ℤ} {A : Form F (Fin n → F)}
      (prev : Path L p s a d) (mem : b ∈ L) (pos : 0 < l)
      (legal : Legal (stretch (edge a b p) b l) (edge a b s) A)
      (off : ∀ i ∉ L, A.val (axis F i) = 0) :
      Path L p s a (d.replace p a b A)

theorem Path.proper {d : Act F n} (h : Path L p s a d) :
    Compact L d.touched p s a d.pin d.map d.form d.tight := by
  induction h with
  | initial u => exact Compact.start u p s
  | step _ u v y w ih => exact Act.output u v ih y w

def Lineage (B : Base V n) (D : V → Act F n) : Prop :=
  ∀ g, Path (B.area g) (B.price g) B.side (B.axis g) (D g)

theorem traced (F : Type) [Field F] (B : Base V n) :
    Lineage B (starter F B) := fun g => .initial (B.mem g)

/-! At a wave every new contact belongs to the corresponding localized history. -/
theorem Lineage.updated
    (v : Lineage B D)
    (h : Synced e B D c ρ π χ)
    (p : ∀ l β, c.Site l β → 0 < l)
    (w : ∀ i ∈ W, i ∉ c.zone)
    (q : Legal (twist (Z₀++W) π) (twist (Z₀++W) χ) H)
    (k : Change e B D D' H Z₀)
    (b : ∀ g, (D' g).pin ∈ B.area g) :
    Lineage B D' := by
  intro g
  obtain ⟨l,β,m,u⟩ := h.hit g
  let L := B.area g
  let a := B.axis g
  let j := (D' g).pin
  let r := B.price g
  let s := B.side
  have ok : Legal (stretch (edge a j r) j l) (edge a j s) (localForm e L H) := by
    apply local_legal u.reach q
    intro i y
    have o : i ∈ β.zone := (u.zone i).mp y
    rw [← Upper.turn_grades a (D g).pin j,← Upper.turn_signs a (D g).pin j]
    simp only [twist,List.mem_append,u.fee i o,u.hue i o,k.mask g i y,
      show i ∉ W from fun b => w i b (m.zone o),or_false]
    exact ⟨rfl,rfl⟩
  rw [k.update]
  exact .step (v g) (b g) (p l β m) ok (local_off e H)

end Ledger

end NR53.Wedge.Spin.Deferred
