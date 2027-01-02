import NR15.Tier.DaStorm
import NR15.Flag.VirtualScheme
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit
open NR53.Branched NR53.Repair NR53.Repair.Actual NR53.Wedge NR53.Wedge.Spin
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Ledger.Columns NR15.Root.Weave
open Matrix Finset Skew Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n o k r t : ℕ} {b : Bool}
  {π π₁ p s : Fin n → ℤ} {ρ : Fin n → Fin n} {q : Fin n → ℕ}
  {α : Spin.Structure (Fin n)} {l : ℤ} {i j : Fin n}
  {c d : Upper (Fin n)} {κ : Archive F (Fin n)} {μ : Replace.Packet F}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

open Queue
variable {V : Type} [Fintype V] [DecidableEq V]
  {Γ : V → Spin.Structure (Fin n)} {jv : V → Fin n} {door wt bot key : V → ℕ}
  {top : ℕ → ℕ} {time : V → ℤ} {g : V} {S : Finset V}
  {η : Archive F (Fin n)} {ν : Replace.Packet F}

variable {B : Base V n} {D : V → Act F n} {f : Fin n → Fin n}
local notation "emb" => Function.Embedding.refl (Fin n)

open Upper.Align NR15.Root.Mid NR15.Flag.Lobby NR53.Branched.Refill
variable {relation : Fin n → Fin n → Prop} {z : Shelf F} {fee : Mem ℤ}
    {χ : Fin n → Bool} {K : Form F (Fin n → F)}

open NR15.Flag.Glass NR53.Branched.UpperFile
namespace Registry
variable {a : Ids} {i₀ : ℕ}


open NR53.Repair.Actual.Middle.Veil.Pinnacle
local notation "hours" => NR53.Repair.Actual.Middle.Veil.Pinnacle.Express.amount
variable [NeZero n] {w : Set (Fin n) → Bool → Prop}

def minutes (μ : Replace.Packet F) (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop)
    (i : Fin n) (k : ℕ) :=
  if i ∈ Old.area n μ k ∧ w (Old.area n μ k) (χ (Old.pin n μ k))
    then (μ.2.1.2 k).2.2.2.1.toNat else 0

theorem unmarked (μ : Replace.Packet F) (χ : Fin n → Bool) (i : Fin n) :
    hours n μ χ (fun _ _ => True) i = allowance μ i.val := by
  apply sum_congr rfl
  intro k _
  simp only [and_true]
  exact if_congr Iff.rfl rfl rfl

def parcel (Γ : V → Spin.Structure (Fin n)) (jv : V → Fin n) (q : Fin n → ℕ)
    (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop) (i : Fin n) (g : V) : ℕ :=
  if i ∈ (Γ g).zone ∧ w (Γ g).zone (χ (jv g)) then q (jv g) else 0

def total (Γ : V → Spin.Structure (Fin n)) (jv : V → Fin n) (q : Fin n → ℕ)
    (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop) (i : Fin n) :=
  ∑ g ∈ univ.filter (fun g => 0 < bead q jv g), parcel Γ jv q χ w i g

theorem total_hit (m : Named c ρ Γ jv time) (h : i ∈ (Γ g).zone) (q : Fin n → ℕ)
    (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop) :
    total Γ jv q χ w i = if w (Γ g).zone (χ (jv g)) then q (jv g) else 0 := by
  unfold total
  rw [sum_eq_single g]
  · simp [parcel,h]
  · intro a _ e
    have g₀ : i ∉ (Γ a).zone := fun t => e (m.unique
      ((m.name a i t).symm.trans (m.name g i h)))
    simp [parcel,g₀]
  intro p
  have y : q (jv g) = 0 := by
    by_contra z
    exact p (mem_filter.mpr ⟨mem_univ _,by simp [bead,z]⟩)
  simp [parcel,y]

theorem total_limit (q : Fin n → ℕ) (m : Named c ρ Γ jv time)
    (e : ∀ i, q i ≤ r) :
    total Γ jv q χ w i ≤ r := by
  by_cases h : ∃ g, i ∈ (Γ g).zone
  · obtain ⟨j,u⟩ := h
    rw [total_hit m u]
    split
    · exact e _
    exact Nat.zero_le _
  have z : total Γ jv q χ w i = 0 := by
    unfold total
    exact sum_eq_zero fun g _ => ite_eq_right (fun t => h ⟨g,t.1⟩)
  exact z.trans_le (Nat.zero_le _)

namespace Numbered
variable {e : Fin (roster z).1 ≃ V} (u : Numbered z r Γ jv e)
include u
local notation "price" => q₀ z.old r
local notation "toll" => bead (price) jv
local notation "doors" => gate z.old r jv
local notation "order₀" => Queue.post (toll) (doors)
local notation "order₁" => Queue.inset (toll) (doors) (code jv)
local notation "plan" => routes z r
local notation "out" => tape (plan) z


theorem minutes_old (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop)
    (i : Fin n) (h : k < z.old.1) :
    minutes (out) χ w i (order₀ k) = minutes z.old χ w i k := by
  have f : (out).2.1.2 (order₀ k) = z.old.2.1.2 k := congrArg Prod.fst (u.copied h).2
  simp only [minutes,Old.pin,u.old_area h,f]
  exact if_congr Iff.rfl rfl rfl

theorem minutes_new (m : Function.Injective (code jv)) (χ : Fin n → Bool)
    (w : Set (Fin n) → Bool → Prop) (i : Fin n) (h : 0 < toll g) :
    minutes (out) χ w i (order₁ g) = parcel Γ jv (price) χ w i g := by
  have f : (out).2.1.2 (order₁ g) = directive z (noted z r) (code jv g) :=
    congrArg Prod.fst (u.added m h).2
  have p : Old.area n (out) (order₁ g) = (Γ g).zone := by
    ext i
    change ((out).2.1.2 _).2.2.2.2 i.val = true ↔ _
    rw [f];exact u.valid.area_iff _ _
  have y : Old.pin n (out) (order₁ g) = jv g := by
    simp [Old.pin,f,directive,code]
  simp only [minutes,parcel,p,y,f,directive,u.valid.slot,Int.toNat_natCast]

theorem minutes_eq (m : Function.Injective (code jv)) (χ : Fin n → Bool)
    (w : Set (Fin n) → Bool → Prop) (i : Fin n) :
    hours n (out) χ w i = hours n z.old χ w i + total Γ jv (price) χ w i := by
  let B := univ.filter (fun g => 0 < toll g)
  have h : Disjoint ((range z.old.1).image (order₀)) (B.image (order₁)) := by
    refine disjoint_left.mpr ?_
    intro k b s
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    obtain ⟨g,f,e⟩ := mem_image.mp s
    exact Queue.split_slots (mem_filter.mp f).2 e.symm
  have inj : Set.InjOn (order₁) B :=
    fun _ p _ t => Queue.unique m (mem_filter.mp p).2 (mem_filter.mp t).2
  have c : (out).1 = order₀ z.old.1 := u.count
  change ∑ k ∈ range (out).1, minutes (out) χ w i k = _
  rw [c,← Queue.cover (k:=z.old.1) (q:=q₀ z.old r) (jv:=jv) m (fun g => (first z.old r jv g).1),sum_union h,
    sum_image (Queue.growing _ _).injective.injOn,sum_image inj]
  congr 1
  · exact sum_congr rfl fun k h => u.minutes_old χ w i (mem_range.mp h)
  exact sum_congr rfl fun k h => u.minutes_new m χ w i (mem_filter.mp h).2

end Numbered
end Registry

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

