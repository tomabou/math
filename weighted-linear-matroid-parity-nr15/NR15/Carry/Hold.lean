import NR15.Carry.Above

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested

open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {lₗ : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w₀ : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}



open NR15.Root.Weave NR53.Phys NR53.Repair.Actual
variable {s₁ s₀ s' : Fin n → Bool} {g₁ : V} {o : ℕ}


variable [NeZero n] {ν : Replace.Packet F} {x : Grid F}
open Agenda Pack

open NR15.Laurel NR15.Root.Migrate
variable {src dst low : Refill.File F} {t l : ℕ}

namespace Colors
variable (w : Colors n₀ x₁ f j B D base Γ src.tape low.tape dst.tape Δ s' c ρ π π₀ H u σ)
include w

open NR15.Height NR15.Root.Phase NR15.Tier.Track NR15.Root.Slice Cut
local notation "α₀" => (orderTag n src.tape)
local notation "β₀" => (orderTag n low.tape)
local notation "γ₀" => (orderTag n dst.tape)
local notation "β₁" => (NR15.Root.Phase.shifted (β₀) π₀ Δ)
local notation "d₁" => (fun o => displace x₁ (src.count + o))
local notation "rt" => (base g+Spin.Structure.nodes (skeleton Γ g))

open Circuit
variable (zd : dst.tape = n₀.script.refreshed n (simulate n₀.script.1 n₀.choices c₀ c₁ x' y'))
  {t₂ : ℕ} {cut : ℕ → Option ℤ} {paid : ℕ → Prop}
variable    (u₀ : Touches (orderTag n dst.tape) cut (↑Δ))

variable (glob : NR53.Recovery.Mid.Fir.Fast.Global (orderTag n low.tape) π₀ Δ)
local notation "walls" => (gates src.tape B x₁ base Γ)

variable {Λ : Set (Fin n)} {T₀ : ℕ}
local notation "d₀" => displace x₁


def holdAt (x₁ : Agenda.Files) (n : ℕ) (μ : Replace.Packet F) (Λ : Set (Fin n))
    (cut : ℕ → Option ℤ) (k : ℕ) :=
  if ∃ i ∈ Λ, i ∈ Old.area n μ k then cut (displace x₁ k) else none


local notation "held" => holdAt x₁ n src.tape Λ cut

variable (nt : NestedFile n src)
 (contact : Touches (orderTag n dst.tape) cut (Λ ∪ ↑Δ)) (clear : Disjoint Λ c.hidden)
 (open₀ : ∀ k < src.count, cut (displace x₁ k) ≠ none → ¬paid (displace x₁ k) →
   ∃ i ∈ Λ, i ∈ arm n src k)
 (strict₀ : ∀ g k, k ∈ Agenda.packet (skeleton Γ) base g → cut (displace x₁ (src.count+k)) ≠ none → ¬paid (displace x₁ (src.count+k)) →
   k < base g+(skeleton Γ g).nodes)

omit w in
theorem present (h : held o ≠ none) :
    (∃ i ∈ Λ, i ∈ arm n src o) ∧ held o = cut (d₀ o) := by
  by_cases v : ∃ i ∈ Λ, i ∈ Old.area n src.tape o
  · exact ⟨v,ite_eq_left v⟩
  exact (h (ite_eq_right v)).elim

include nt zd open₀ in
theorem top_tally (v : o < src.count) :
    NR15.Height.tally (γ₀) cut (d₀ o) - (if paid (d₀ o) then (5:ℤ) else 0) ≤
      NR15.Height.tally (α₀) (held) o := by
  by_cases x : held o = none
  · rw [idle _ x]
    by_cases y : cut (d₀ o) = none
    · rw [idle _ y];split <;> omega
    have f : paid (d₀ o) := by
      by_contra b
      have s : held o = cut (d₀ o) := ite_eq_left (open₀ _ v y b)
      exact y (s.symm.trans x)
    rw [ite_eq_left f,NR15.Height.tally]
    have := (meet_bound (cut (d₀ o)) (beginAt (γ₀) (d₀ o)) (lengthAt (γ₀) (d₀ o))).2
    split <;> omega
  obtain ⟨a,b⟩ := w.upper_data zd v
  obtain ⟨⟨r,h,g⟩,s⟩ := present (src:=src) x
  have z : linked (γ₀) cut (d₀ o) → linked (α₀) (held) o := by
    rintro (m|⟨j,y,u⟩)
    · exact (x (s.trans m)).elim
    obtain ⟨l,p,rfl⟩ := w.upper_edge v y
    refine .inr ⟨l,p,?_⟩
    obtain ⟨i,z,m,q₀,d,_⟩ := p
    have u₁ := nt o l m q₀ (Set.not_disjoint_iff.mpr ⟨i,z,d⟩)
    have p₁ : held l = cut (d₀ l) := ite_eq_left ⟨r,h,u₁ g⟩
    rw [s,←b,p₁]
    exact u
  rw [NR15.Height.tally,NR15.Height.tally,s,a,b]
  split_ifs <;> first | omega | tauto

omit w in
theorem staying : Touches (α₀) (held) Λ := fun _ _ b => (present (src:=src) b).1

end Colors
end NR53.Wedge.Spin.Deferred.Nested
