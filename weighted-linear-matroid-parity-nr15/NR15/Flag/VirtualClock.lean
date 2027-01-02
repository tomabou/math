import NR15.Flag.VirtualTime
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


local notation "hours" => NR53.Repair.Actual.Middle.Veil.Pinnacle.Express.amount
variable [NeZero n]

theorem duration_bound (μ : Replace.Packet F) (χ : Fin n → Bool)
    (w : Set (Fin n) → Bool → Prop) (i : Fin n) :
    hours n μ χ w i ≤ allowance μ i.val := by
  rw [← unmarked μ χ i]
  apply sum_le_sum
  intro k _
  by_cases e : i ∈ Old.area n μ k
  · rw [ite_eq_left (And.intro e trivial)]
    split
    · exact le_rfl
    exact Nat.zero_le _
  simp [e]

namespace Scheme
variable (x : Scheme V z c ρ r)
local notation "sink" => tape (routes z r) z
local notation "rate₀" => q₀ z.old r

include x

theorem at_site (e : c.Site l α) (h : i ∈ α.zone) (χ : Fin n → Bool)
    (w : Set (Fin n) → Bool → Prop) :
    hours n (sink) χ w i =
      hours n z.old χ w i + if w α.zone (χ (ρ i)) then r - allowance z.old i.val else 0 := by
  obtain ⟨g,rfl,_⟩ := x.names.covers _ _ e
  rw [x.pass.minutes_eq x.names.directory.inj,total_hit x.names h,x.names.name g i h]
  change _ = _ + if _ then rate₀ i else 0
  rw [(x.names.moved x.sort).clock x.room h]

theorem not_held (e : i ∉ c.hidden) (χ : Fin n → Bool)
    (w : Set (Fin n) → Bool → Prop) :
    hours n (sink) χ w i = hours n z.old χ w i := by
  rw [x.pass.minutes_eq x.names.directory.inj]
  apply Nat.add_eq_left.mpr
  apply sum_eq_zero
  intro g _
  have u : i ∉ (x.parts g).zone := fun h => e ((x.names.hit g).below h)
  simp [parcel,u]

theorem wall (e : c.Site l α) (h : i ∈ α.zone) :
    ∃ l', x.result.Site l' α ∧
      l'+allowance (sink) i.val = l+allowance z.old i.val := by
  obtain ⟨j,v,w⟩ := x.room.origin ((x.sort.props.2.2.2.2.1 _ _).mp e)
  refine ⟨_,v,?_⟩
  have a := x.at_site e h (fun _ => true) (fun _ _ => True)
  rw [unmarked,unmarked,ite_eq_left trivial] at a
  change allowance (sink) i.val = allowance z.old i.val + rate₀ i at a
  rw [a,w i h]
  omega

theorem clipped (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop) (i : Fin n) :
    hours n (sink) χ w i ≤ max (hours n z.old χ w i) r := by
  by_cases e : i ∈ c.hidden
  · obtain ⟨l,α,y,h⟩ := hit_site e
    rw [x.at_site y h]
    have := duration_bound z.old χ w i
    split <;> omega
  rw [x.not_held e]
  exact le_max_left _ _

end Scheme
end Registry

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

