import NR53.WideLabTrialPages
import NR53.WideLabTrialColumn

/-! The physical pin of every old record identifies its unique lower block in constant time. -/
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

variable {κ₀ : Archive F (Fin n)} {start : V → ℕ}

theorem probe_span {o : ℕ} {Q : FamilyOut F (Fin n)} {π₀' p₀ s₀ : Fin n → ℤ}
    {α : Spin.Structure (Fin n)}
    (h : Spin.Taped (Probe κ₀ π₀ s C) false o α π₀' p₀ s₀ Q G) :
    κ₀.Span o (o+α.nodes) α.zone := by
  induction h with
  | void | pair => exact .empty
  | merge _ _ d a b =>
    rw [Spin.Structure.nodes,← Nat.add_assoc]
    exact a.join b d
  | raise _ _ h _ _ _ _ _ _ e a =>
    rw [Spin.Structure.nodes,← Nat.add_assoc]
    exact a.next h e.old
  | adjust _ _ _ a => exact a

theorem Shelves.inside (u : Shelves B C root π₀ τ₀ P γ U κ₀ start) (g : V) :
    κ₀.Span (start g) (start g + (γ g).nodes) (B.area g) := by
  obtain ⟨q,_,_,_,_,_,r,_⟩ := u.stored g
  rw [← q]
  exact probe_span r

def Ends (B : Base V n) (γ : V → Spin.Structure (Fin n))
    (ω : Replace.Packet F) (own : Mem ℕ) (start : V → ℕ) :=
  ∀ g, start g+(γ g).nodes < ω.1 ∧
    ∀ i, i < ω.1 →
      (own (ω.2.1.2 i).1 = B.rank g ↔ start g ≤ i ∧ i ≤ start g+(γ g).nodes)

theorem Shelves.ends {ω : Replace.Packet F} {own : Mem ℕ}
    (u : Shelves B C root π₀ τ₀ P γ U (orderTag n ω) start)
    (lim : ∀ g, Collect.Limits (orderTag n ω) (start g) (start g+(γ g).nodes) (B.area g))
    (w : ∀ g, ∀ i : Fin n, own i.val = B.rank g ↔ i ∈ B.area g)
    (z : ∀ i, i < ω.1 → ∃ k : Fin n, (ω.2.1.2 i).1 = k.val ∧ (orderTag n ω).zone i k) :
    Ends B γ ω own start := by
  intro g
  have t := u.stamp g
  refine ⟨t.valid,?_⟩
  intro i h
  obtain ⟨k,v,y⟩ := z i h
  rw [v,w]
  refine ⟨fun b => lim _ _ h _ b y,?_⟩
  rintro ⟨a,b⟩
  rcases eq_or_lt_of_le b with rfl|d
  · exact (t.area _).mp y
  exact (u.inside g).inside _ a d _ y

theorem Recipe.owner (a : Recipe B x C root s r p₁ D₀ H₀ stack d₀ τ₀ R ν P)
    (g : V) (i : Fin n) : (tables n r D₀ H₀ x).owners i.val = B.rank g ↔ i ∈ B.area g := by
  rw [Rescan.Period.owner_at,a.anchors.region]
  exact a.verified.by_cut (a.anchors.cuts g).1

end Ledger
end NR53.Wedge.Spin.Deferred
