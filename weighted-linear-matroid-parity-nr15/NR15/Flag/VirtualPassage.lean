import NR15.Flag.VirtualClock
import NR15.Blank.Passage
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


namespace Scheme
variable (x : Scheme V z c ρ r)
local notation "sink" => tape (routes z r) z
local notation "rate₀" => q₀ z.old r

include x


theorem passage (N H a : ℕ) (v : Shelf.Ok z c f ρ π p χ Q A K) (h : Strong c) :
    Passage N H a (Equiv.refl _) c ρ z.old χ x.result ρ (sink) χ r 0 := by
  have s := v.tape.clean.build
  have u := (x.consistent v h).tape.clean.build
  refine ⟨fun i => by rw [x.shade];rfl,?_,?_,?_⟩
  · intro d₀ β y
    obtain ⟨l₁,k⟩ := x.sites y
    refine ⟨l₁,β,k,rfl,?_⟩
    intro i e
    obtain ⟨l₂,z₁,a₁⟩ := x.wall k e
    obtain ⟨rfl,_⟩ := NR15.Flag.Lobby.unique u.separate y z₁ e e
    exact ⟨by simp [a₁],rfl⟩
  · intro i _
    have w := x.clipped χ (fun _ _ => True) i
    rw [unmarked,unmarked] at w
    rw [max_comm,add_zero]
    exact w
  intro k _ i
  unfold dues
  rw [add_zero, Equiv.refl_apply]
  by_cases g : i ∈ c.hidden
  · obtain ⟨l₁,β,y,e⟩ := hit_site g
    obtain ⟨j,t,w⟩ := x.room.origin ((x.sort.props.2.2.2.2.1 _ _).mp y)
    have m : x.result.Site (l₁-j) β := t
    have p₁ := m.positive u
    rw [ledger_at s.separate y e,ledger_at u.separate m e,x.at_site y e]
    change _ + (if _ then rate₀ i else 0) + _ ≤ _
    rw [w i e]
    split <;> omega
  have g' : i ∉ x.result.hidden := x.shade.symm ▸ g
  rw [ledger_clear g,ledger_clear g',x.not_held g]

end Scheme
end Registry

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

