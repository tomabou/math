import NR15.Carry.Combine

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


local notation "held" => holdAt x₁ n src.tape Λ cut

variable (nt : NestedFile n src)
 (contact : Touches (orderTag n dst.tape) cut (Λ ∪ ↑Δ)) (clear : Disjoint Λ c.hidden)
 (open₀ : ∀ k < src.count, cut (displace x₁ k) ≠ none → ¬paid (displace x₁ k) →
   ∃ i ∈ Λ, i ∈ arm n src k)
 (strict₀ : ∀ g k, k ∈ Agenda.packet (skeleton Γ) base g → cut (displace x₁ (src.count+k)) ≠ none → ¬paid (displace x₁ (src.count+k)) →
   k < base g+(skeleton Γ g).nodes)

variable {N₂ H₂ b₀ : ℕ} {u₂ : Mem Bool}
  (depth : Deep (Cut.big (NR15.Root.Slice.sort N₂ H₂ b₀) (Bands.colors n f)) c)
  (bits : Bands.colors n u₂ = s')
local notation "th" => NR15.Root.Slice.sort N₂ H₂ b₀

include zd glob nt clear

include depth bits in
theorem merged_low (h : NR15.Root.Tidy.LowInvoice n src.tape (· ∈ Λ) T₀ N₂ H₂ b₀ f) :
    NR15.Root.Tidy.LowInvoice n dst.tape (· ∈ (Λ ∪ (↑Δ : Set (Fin n))))
      (T₀+32*Δ.card) N₂ H₂ b₀ u₂ := by
  let Y := Λ ∪ (↑Δ : Set (Fin n))
  refine ⟨Y.toFinset.toList,fun i e => by simpa only [mem_toList,Set.mem_toFinset] using e,?_⟩
  intro cut touch free
  have p : {i | i ∈ Y.toFinset.toList} = Y := by ext; simp
  rw [p] at touch
  unfold Y at touch
  obtain ⟨Z,z,g₀⟩ := h.amount
  have r : Touches (α₀) (holdAt x₁ n src.tape Λ cut) {i | i ∈ Z} := by
    intro k b t
    obtain ⟨i,e,v⟩ := present (src:=src) t |>.1
    exact ⟨i,z _ e,v⟩
  have b := g₀ _ r (fun k v m => by
    obtain ⟨⟨i,t,q⟩,p⟩ := present (src:=src) m
    apply (w.above_iff depth bits v).mpr
    refine ⟨free _ (w.bound₀ v) (fun x => m (p.trans x)),?_⟩
    rintro ⟨i,w₁,x⟩
    rw [←w.top_area v] at w₁
    obtain ⟨g',z'⟩ := w.maps.sync.all _ (w.source _ x)
    apply free _ (w.bound₀ v) (fun x => m (p.trans x))
    change Cut.big (th) (Bands.colors n u₂) (Old.area n dst.tape _)
    rw [bits,←w.top_area v]
    exact upward _ _ (w.region v w₁ z') (w.big depth g'))
  have x := w.jointly zd glob nt touch clear (paid:=fun _ => False) (T₀:=T₀)
    (fun k v m _ => by
      by_contra a
      obtain ⟨i,e,y⟩ := w.hot_active v m a touch
      obtain ⟨g',z'⟩ := w.maps.sync.all _ y
      apply free _ (w.bound₀ v) m
      change Cut.big (th) (Bands.colors n u₂) (Old.area n dst.tape _)
      rw [bits,←w.top_area v]
      exact upward _ _ (w.region v e z') (w.big depth g'))
    (fun _ k h m _ => w.small_strict depth bits h (free _ (w.bound₁ (w.maps.leg h)) m))
    b
  simpa using x

theorem merged_full (en : LedgerAt src.tape B t₂)
    (h : NR15.Root.Tidy.Invoice n src.tape (· ∈ Λ) T₀) :
    NR15.Root.Tidy.Invoice n dst.tape (· ∈ (Λ ∪ (↑Δ : Set (Fin n))))
      (T₀+32*Δ.card+5*(Fintype.card V*(t₂+1))) := by
  let Y := Λ ∪ (↑Δ : Set (Fin n))
  refine ⟨Y.toFinset.toList,fun i e => by simpa only [mem_toList,Set.mem_toFinset] using e,?_⟩
  intro cut touch
  have p : {i | i ∈ Y.toFinset.toList} = Y := by ext; simp
  rw [p] at touch
  unfold Y at touch
  obtain ⟨Z,z,g₀⟩ := h.amount
  have r : Touches (α₀) (holdAt x₁ n src.tape Λ cut) {i | i ∈ Z} := by
    intro k b t
    obtain ⟨i,e,v⟩ := present (src:=src) t |>.1
    exact ⟨i,z _ e,v⟩
  have x := w.jointly zd glob nt touch clear (paid:=fun k => k ∈ walls) (T₀:=T₀)
    (fun k v m h => by
      by_contra a
      obtain ⟨i,e,y⟩ := w.hot_active v m a touch
      obtain ⟨g',z'⟩ := w.maps.sync.all _ y
      exact h (mem_biUnion.mpr ⟨g',mem_univ _,mem_insert_of_mem
        (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr v,w.region v e z' (B.mem g')⟩,rfl⟩)⟩))
    (fun _ _ y _ h₀ => w.strict_in y h₀) (g₀ _ r)
  push_cast
  apply x.trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by decide))
  rw [←Nat.cast_one (R:=ℤ), ← Nat.cast_add, ←Nat.cast_mul]
  exact Nat.cast_le.mpr ((card_le_card (fun k f =>
    (@mem_filter ℕ (fun i => i ∈ walls) (fun _ => Classical.propDecidable _) _ _).mp f |>.2)).trans (charge_gate en))

end Colors
end NR53.Wedge.Spin.Deferred.Nested

