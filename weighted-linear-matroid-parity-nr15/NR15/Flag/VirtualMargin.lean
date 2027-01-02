import NR15.Flag.VirtualTape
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



def duration (μ : Replace.Packet F) (i k : ℕ) :=
  if has μ i k then (μ.2.1.2 k).2.2.2.1.toNat else 0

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


theorem old_sum (i : ℕ) :
    ∑ k ∈ (range z.old.1).image (order₀), duration (out) i k = allowance z.old i := by
  rw [sum_image (Queue.growing _ _).injective.injOn]
  apply sum_congr rfl
  intro k h
  have d : (out).2.1.2 (order₀ k) = z.old.2.1.2 k := congrArg Prod.fst
    (u.copied (mem_range.mp h)).2
  unfold duration has
  rw [d]

theorem reserve (m : Function.Injective (code jv)) (i : Fin n) (h : i ∈ (Γ g).zone) :
    allowance z.old i.val + price (jv g) ≤ allowance (out) i.val := by
  let X := (range z.old.1).image (order₀)
  have y : X ⊆ range (out).1 := by
    intro k a
    obtain ⟨l,o,rfl⟩ := mem_image.mp a
    exact mem_range.mpr (u.copied (mem_range.mp o)).1
  rw [← u.old_sum]
  change (∑ k ∈ X, duration (out) i.val k) + price (jv g) ≤
    ∑ k ∈ range (out).1, duration (out) i.val k
  by_cases a : price (jv g) = 0
  · rw [a,add_zero];exact sum_le_sum_of_subset y
  have g₀ : 0 < toll g := by simp [bead,a]
  have b := u.added m g₀
  have p : order₁ g ∉ X := by
    intro b
    obtain ⟨k,_,e₀⟩ := mem_image.mp b
    exact Queue.split_slots g₀ e₀
  have w : duration (out) i.val (order₁ g) = price (jv g) := by
    have d : (out).2.1.2 (order₁ g) = directive z (noted z r) (code jv g) :=
      congrArg Prod.fst b.2
    unfold duration has
    rw [d]
    simp [directive,(u.valid.area_iff _ _).mpr h,u.valid.slot]
  rw [add_comm,← w,← sum_insert p]
  exact sum_le_sum_of_subset (insert_subset (mem_range.mpr b.1) y)

theorem margin {R : ℕ} (m : Named c ρ Γ jv time) (a : Room (price) r c)
    (h : Margin c z.old R) : Margin (place r c) (out) R := by
  intro l α d
  obtain ⟨t,v,y⟩ := a.site d
  obtain ⟨i,w,h₀⟩ := h _ _ v
  obtain ⟨g,rfl,_⟩ := m.covers _ _ v
  have h₁ := u.reserve m.directory.inj i w
  rw [y _ (m.inside g)] at h₁
  exact ⟨i,w,by omega⟩
end Numbered
end Registry

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

