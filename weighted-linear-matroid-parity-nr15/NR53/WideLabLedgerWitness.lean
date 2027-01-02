import NR53.WideLabLedgerArchive
import NR53.WideLabLedgerCard

/-! The original lower operators are fixed at entrance and independent of all later ledger events. -/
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
open Branched.Rescan.Period Front Phys Phys.Bands.Level
variable {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {a₀ : Tables} {D₀ H₀ : ℕ}
open Packing Phys.Reader Skew.Hubs Wedge.Recover Recovery
variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
variable {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

structure Original (B : Base V n) (P : V → Tagged F (Fin n) (Fin p₁))
    (τ₀ : Fin n → Fin p₁ → Prop) (π₀ : Fin n → ℤ)
    (γ : V → Spin.Structure (Fin n))
    (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) : Prop where
  odd : ∀ i, B.side i % 2 = 1
  cards : ∀ g, Crop.Card τ₀ (P g) (B.area g) (B.axis g) π₀ (B.price g) B.side (γ g) (U g)

theorem Original.spin (v : Original B P τ₀ π₀ γ U) (g : V) : Spin (U g) := by
  obtain ⟨P₀,A₀,A,w,h,b,_,_,_,_,u,_⟩ := (v.cards g).hidden
  rw [u]
  exact b.operator.chain (lift_spin _ _ _ _)

theorem Original.confined (v : Original B P τ₀ π₀ γ U) (g : V) :
    Confined (U g) (B.area g) := by
  obtain ⟨P₀,A₀,A,w,h,b,_,_,a,y,u,_⟩ := (v.cards g).hidden
  have c := b.confined
  rw [(v.cards g).zone] at c
  rw [u]
  exact c.thenOp (isolated (B.mem g) a y)

/-! Read the old lower operators, including the exact tagged words, directly from the archived plates. -/
def Witness (B : Base V n) (x : Cabinet F) (C : Matrix (Fin n) (Fin n) F)
    (root : Fin n → Fin n) (d₀ : V → ℕ)
    (γ : V → Spin.Structure (Fin n))
    (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) :=
  ∀ g, respects root (γ g) ∧ ∃ u,
     Phys.Tree C root (past x (d₀ g)) (B.axis g) (B.area g) u ∧
     Spin.Samples (B.area g) (U g) u C

set_option maxHeartbeats 1200000 in
theorem Recipe.original (a : Recipe B x C root s r p₁ D₀ H₀ stack d₀ τ₀ R ν P)
    (id : Credentials.Identifies τ₀ root) :
    ∃ γ U, Original B P τ₀ (leafPrice n x) γ U ∧ Witness B x C root d₀ γ U := by
  have v := a.verified
  have col := a.color
  subst s
  have q (g : V) : ∃ β U₀,
      Crop.Card τ₀ (P g) (B.area g) (B.axis g) (leafPrice n x)
        (B.price g) B.side β U₀ ∧
      respects root β ∧ ∃ u, Phys.Tree C root (past x (d₀ g)) (B.axis g) (B.area g) u ∧
        Spin.Samples (B.area g) U₀ u C := by
    obtain ⟨d,Q,β,A₀,u,h,c,_,w,_,f,_⟩ := a.load g
    rw [a.anchors.region g] at w f ⊢
    obtain ⟨_,_,_,_,old⟩ := v.branch h.member
    have z := Credentials.certified id v.pairs v.odd (a.book.records g) h.raw old
    have small : ∀ i ∉ cell x (d₀ g) (B.axis g),
        vector (B.axis g) d (cell x (d₀ g) (B.axis g)) i = 0 :=
      fun i m => ite_eq_right m
    have off : ∀ i ∉ cell x (d₀ g) (B.axis g),
        (wall d (cell x (d₀ g) (B.axis g))).val (axis F i) = 0 := fun _ m => wall_miss m
    have pin := pinned h.info h.member
    have alone := isolated (h:=pin) h.member off small
    rw [← c]
    refine ⟨β,_,⟨h.zone,⟨Q,A₀,_,_,pin,h.built,wall_law h.info,approved h.info,
      off,small,rfl,h.unit,?_⟩⟩,h.grouping,u,h.raw,h.sample⟩
    intro b B₀ G J a b' ev nz
    exact Credentials.issued z h.built h.zone h.unit (f 1 (by decide)) w alone h.sample ev nz
  choose γ U g using q
  exact ⟨γ,U,⟨v.odd,fun i => (g i).1⟩,fun i => (g i).2⟩

end Ledger

end NR53.Wedge.Spin.Deferred
