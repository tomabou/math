import NR15.Root.HiSignal
import NR15.Flag.EpochFare

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Wedge NR53.Skew NR53.Skew.Hubs
open NR53.Branched.Rescan.Period NR53.Phys.Reader NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {n m r p r' p' : ℕ}
  {S : Selection r} {T : Selection r'} {a : Layout p S n} {a' : Layout p' T m}
  {C G : Matrix (Fin n) (Fin n) F} {B : Matrix (Fin m) (Fin m) F}
  {z₀ z₁ : Depot F} {x₀ x₁ : Tableau F} {v₀ v₁ : Addr} {mp : Courier.Mix F}
  {Z : Set (Fin n)}
open NR53.Phys.Bands

open NR15.Tier NR15.Tier.Market NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Flag.Aux.Epoch
open scoped symmDiff

theorem shown_matrix {A : Mat F r p} {w : Fin p → ℤ} {J : Selection p} {l : Ordinary.Answer}
    {h : ℕ} {L : Prices r h} {d₀ : Packing.IndexStack F}
    {τ : Reprice.Task (Ordinary.Name p S) n} {s : Fin n → ℤ}
    (u : Branched.Full A w L J S l (z₀,x₀,v₀) d₀) (h₀ : Branched.Filed τ C s z₀) :
    readable n x₀ = C := by
  obtain ⟨m,ν,D,π,b,_,_,q⟩ := u.shared
  have t := b.filed.length.symm.trans h₀.length
  subst m
  obtain ⟨_,p⟩ := b.filed.trace.physical
  obtain ⟨_,c⟩ := h₀.trace.physical
  exact q.fields.trans (Twig.single p c).2

theorem raw (d : Market.Desk F) :
    readable d.n d.x.1.2.2.1.2.1 = d.C :=
  shown_matrix d.opened.full d.q.filed

theorem clear (d : Market.Desk F) : ∀ i, i ∉ used d ∅ (d.t.read d.x).live := by
  intro i t
  have e : i ∈ (layout d.τ).used ∅ (d.t.read d.x).live := t
  rcases List.mem_append.mp e with w|w
  · obtain ⟨j,y,_⟩ := ((layout d.τ).real).mp w
    exact notMem_empty _ y
  obtain ⟨j,y,_⟩ := ((layout d.τ).single).mp w
  exact y j.property

theorem tied (d : Market.Desk F) :
    let x := d.t.read d.x
    Tight d.t.array.matrix (markedCost d.t.charge x.marks) x.dual x.chosen x.live
      (x.chosen ∆ (∅ : Selection d.t.pairs)) x.live := by
  intro x
  have h : x.chosen ∆ (∅ : Selection d.t.pairs) = x.chosen := by ext; simp [mem_symmDiff]
  erw [h]
  exact Tight.refl d.opened.prepared.valid.basis

end Logbook
end NR15.Root.High
