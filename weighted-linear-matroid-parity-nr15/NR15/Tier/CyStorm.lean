import NR15.Tier.CxStorm
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open Phys Phys.Reader Phys.Reader.Collect Branched Rescan.Period
open Actual.Forest NR15 NR15.Root NR15.Flag NR15.Flag.RT
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    {κ κ' η : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
    {χ : Fin n → Bool} {p q s π π' : Fin n → ℤ} {r : Bool}
    {α β : Spin.Structure (Fin n)} {γ ζ : Upper (Fin n)}
    {P Q : FamilyOut F (Fin n)} {A₀ A₁ B₀ C₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {root : Fin n → Fin n} {X Y Δ : Set (Fin n)} {fees : Mem ℤ}
    {rel : Fin n → Fin n → Prop} {gate : Set (Fin n) → Prop}
    {K H₀ : Form F (Fin n → F)} {σ : Session F (Fin n)}
    {J : Matrix (Fin n) (Fin n) F}

open Actual.Middle.Veil.Prefixes
variable {τ : Fin n → ℤ} {ρ : Fin n → Fin n}



open Finset Front NR15.Watch NR15.Tier.Track
variable {w : Set (Fin n) → Bool → Prop} {z y : Cabinet F} {h : Pile F} {t₀ T : ℕ}

namespace Span

variable (a : Charted n κ χ z) (v : Charted n η χ y) {t₂ : ℤ}

include a v

theorem agree (p : Watch.Paths n z y i t₂)
    (e : t₀ ∈ hours η χ w i y) (b : (t₀:ℤ) + t₂ < Repair.length (piles n y i))
    (r : TrueDepth (piles n z i)) : t₀ ∈ hours κ χ w i z := by
  obtain ⟨k,u,x,g,t⟩ := (at_time v).mp e
  have l : t₀ < Repair.length (piles n z i) := by have := p.cost;omega
  obtain ⟨m,h⟩ := some_tick r l
  obtain ⟨o,r₀,d,rfl⟩ := a.event (i:=i) h.base h.range
  obtain ⟨t',p₀⟩ := p.tick _ _ h b
  have j := NR15.Radius.Tick.unique t' t
  have pin : Old.pin n κ o = Old.pin n η k := by
    apply Fin.ext
    rw [← a.tip r₀ d,← v.tip u x,← j]
    exact p₀
  have z₀ : Old.area n κ o = Old.area n η k := by
    ext t
    have u₁ (l) : Watch.Aligned z i t (mountSlot κ i o) l ↔ Watch.Aligned y i t (mountSlot η i k) l := by
      rw [← j]
      exact p.synced _ _ h b t l
    exact ⟨fun i₁ => (v.marked u x (Nat.succ_pos _) ((u₁ _).mp (a.align r₀ d i₁))).1,
      fun i₁ => (a.marked r₀ d (Nat.succ_pos _) ((u₁ _).mpr (v.align u x i₁))).1⟩
  exact (at_time a).mpr ⟨o,r₀,d,by rwa [z₀,pin],h⟩

theorem toll (p : Watch.Paths n z y i t₂)
    (e : t₂ ≤ (T:ℤ)) (r : TrueDepth (piles n z i)) :
    amount n η χ w i ≤ amount n κ χ w i + T := by
  let m := Repair.length (piles n y i)
  have c : hours η χ w i y ⊆ hours κ χ w i z ∪ Ico (m-T) m := by
    intro t x
    have b : t < m := bound v x
    by_cases h : t < m-T
    · exact mem_union_left _ (agree a v p x (show (t:ℤ) + t₂ < (m:ℤ) by omega) r)
    exact mem_union_right _ (mem_Ico.mpr ⟨le_of_not_gt h,b⟩)
  have l := (card_le_card c).trans (card_union_le _ _)
  rw [card v,card a,Nat.card_Ico] at l
  exact l.trans (Nat.add_le_add_left (by omega) _)

theorem switched (p : Prefixes.Pass n T z y) (r : ∀ i, TrueDepth (piles n z i))
    (w : Set (Fin n) → Bool → Prop) (i : Fin n) :
    amount n η χ w i ≤ amount n κ χ w i + T := by
  obtain ⟨_,e,x,_⟩ := p i
  exact toll a v x e (r i)
end Span
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
