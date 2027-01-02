import NR15.Tier.CyStorm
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


namespace Light

variable {t₂ : ℤ}


def support (z : Cabinet F) (i : Fin n) (k : ℕ) : Set (Fin n) :=
  {j | ∃ l, 0 < l ∧ Watch.Aligned z i j k l}

def mask (z : Cabinet F) (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop)
    (i : Fin n) (k : ℕ) :=
  ∃ a : Fin n, pointed z i.val k = a.val ∧ w (support z i k) (χ a)

def times (z : Cabinet F) (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop) (i : Fin n) :=
  (range (Repair.length (piles n z i))).filter fun t : ℕ =>
    ∃ k, Watch.Tick (piles n z i) k t ∧ mask z χ w i k

def amountAt (z : Cabinet F) (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop) (i : Fin n) :=
  (times z χ w i).card

theorem mem_times :
    t₀ ∈ times z χ w i ↔ ∃ k, Watch.Tick (piles n z i) k t₀ ∧ mask z χ w i k := by
  rw [times,mem_filter]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  obtain ⟨k,h,_⟩ := h
  exact mem_range.mpr ((Int.ofNat_lt.mp h.hi).trans_le (Span.roof_le h.range))

theorem time_lt (e : t₀ ∈ times z χ w i) : t₀ < Repair.length (piles n z i) :=
  mem_range.mp (mem_filter.mp e).1

theorem support_at (a : Charted n κ χ z) (u : k < κ.1) (x : i ∈ Old.area n κ k) :
    support z i (mountSlot κ i k) = Old.area n κ k :=
  Set.ext fun _ => ⟨fun ⟨_,v,h⟩ => (a.marked u x v h).1,
    fun h => ⟨_,Nat.succ_pos _,a.align u x h⟩⟩

theorem amount_charted (a : Charted n κ χ z) (w : Set (Fin n) → Bool → Prop) (i : Fin n) :
    amountAt z χ w i = amount n κ χ w i := by
  unfold amountAt
  rw [← Span.card (i:=i) (w:=w) a]
  congr 1
  ext t
  rw [mem_times,Span.at_time a]
  constructor
  · rintro ⟨k,h,j,e,r⟩
    obtain ⟨o,u,x,rfl⟩ := a.event (i:=i) h.base h.range
    have p : Old.pin n κ o = j := Fin.ext ((a.tip u x).symm.trans e)
    exact ⟨o,u,x,by rwa [← support_at a u x,p],h⟩
  rintro ⟨k,u,x,g,h⟩
  exact ⟨_,h,_,a.tip u x,by rwa [support_at a u x]⟩

theorem synced (p : Watch.Paths n z y i t₂)
    (e : t₀ ∈ times y χ w i) (b : (t₀:ℤ) + t₂ < Repair.length (piles n y i))
    (r : TrueDepth (piles n z i)) : t₀ ∈ times z χ w i := by
  obtain ⟨k,g,j,d,a⟩ := mem_times.mp e
  have l : t₀ < Repair.length (piles n z i) := by have := p.cost;omega
  obtain ⟨m,h⟩ := some_tick r l
  obtain ⟨t',p₀⟩ := p.tick _ _ h b
  obtain rfl := NR15.Radius.Tick.unique t' g
  have eq : support z i m = support y i m := by
    ext u
    unfold support
    simp only [Set.mem_setOf_eq,p.synced _ _ h b]
  exact mem_times.mpr ⟨m,h,j,p₀.trans d,by rwa [eq]⟩

theorem toll (p : Watch.Paths n z y i t₂)
    (e : t₂ ≤ (T:ℤ)) (r : TrueDepth (piles n z i))
    (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop) :
    amountAt y χ w i ≤ amountAt z χ w i + T := by
  let m := Repair.length (piles n y i)
  have c : times y χ w i ⊆ times z χ w i ∪ Ico (m-T) m := by
    intro t x
    have b : t < m := time_lt x
    by_cases h : t < m-T
    · exact mem_union_left _ (synced p x (show (t:ℤ) + t₂ < (m:ℤ) by omega) r)
    exact mem_union_right _ (mem_Ico.mpr ⟨le_of_not_gt h,b⟩)
  have l := (card_le_card c).trans (card_union_le _ _)
  rw [Nat.card_Ico] at l
  exact l.trans (Nat.add_le_add_left (by omega) _)

end Light
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
