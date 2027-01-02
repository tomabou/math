import NR15.Tier.BxStorm
import NR15.Flag.RRMove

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


namespace Arc

structure Start (κ : Replace.Packet F) (σ : Session F (Fin n)) (π : Fin n → ℤ)
    (o : ℕ) (L : Set (Fin n)) (τ : Fin n → ℤ) : Prop where
  old : ∃ A J, Wedge.Spin A ∧ Confined A J ∧ Disjoint J L ∧ (orderTag n κ).Shows o A
  next : ∃ B, Prior σ o L B
  prices : σ.Start ∅ o L τ
  base : ∀ i ∈ L, τ i = π i
  fresh : (orderTag n κ).Fresh o L

namespace Start

variable (u : Start κ σ π o X τ)
include u

theorem sub (e : Y ⊆ X) : Start κ σ π o Y τ := by
  obtain ⟨A,J,a,b,c,d⟩ := u.old
  obtain ⟨B,h,⟨V,f,g⟩,k⟩ := u.next
  exact ⟨⟨A,J,a,b,c.mono_right e,d⟩,⟨B,h,⟨V,f,g.mono_right e⟩,k⟩,
    fun i m => u.prices i (e m),fun i m => u.base i (e m),u.fresh.sub e⟩

theorem reset (e : ∀ i ∈ X, π' i = τ i) : Start κ σ π o X π' :=
  ⟨u.old,u.next,fun i m => by rw [e i m]; exact u.prices i m,
    fun i m => (e i m).trans (u.base i m),u.fresh⟩

end Start

set_option maxHeartbeats 1400000 in
theorem Start.across (u : Start κ σ π o (γ.zone ∪ X) τ)
    (e : Disjoint γ.zone X)
    (t : Upper.Kept (orderTag n κ).Known r o γ root τ p s P A₀)
    (odd : ∀ i, s i % 2 = 1)
    (feed : (orderTag n κ).Feed ∅ π K σ)
    (raw : FitsInside γ.full A₀ (physical K)) :
    Start κ σ π (o+γ.nodes) X τ := by
  obtain ⟨A,J,a,b,c,d⟩ := u.old
  obtain ⟨B,h,⟨V,f,g⟩,k⟩ := u.next
  obtain ⟨m,y⟩ := t.old feed (fun i l => u.base i (.inl l)) raw a b
    (c.mono_right Set.subset_union_left) d
  have pre : Prior σ o γ.zone B := ⟨h,⟨_,f,g.mono_right Set.subset_union_left⟩,k⟩
  have x : Chose ∅ γ.zone A₀ 1 :=
    ⟨[],List.nodup_nil,fun _ => by simp,m.built.confined.one.symm⟩
  obtain ⟨_,_,_,_,A₁,_,_,_,v,_,w,z⟩ :=
    m.traverse odd m.built.good.sound.empty one_ne_zero x (fun i l => u.prices i (.inl l)) pre
  exact ⟨⟨A.trans A₀,_,a.chain m.built.operator,b.join m.built.confined,
    Set.disjoint_union_left.mpr ⟨c.mono_right Set.subset_union_right,e⟩,y⟩,
    ⟨B.trans A₁,h.chain v.build.operator,⟨_,f.join v.link.fresh,
      Set.disjoint_union_left.mpr ⟨g.mono_right Set.subset_union_right,e⟩⟩,z⟩,
    fun i l => (w.away i (Set.disjoint_left.mp e.symm l)).1.trans (u.prices i (.inr l)),
    fun i l => u.base i (.inr l),u.fresh.next e t.taped.span⟩

theorem area (h : k < κ.1) (fees : Mem ℤ) :
    Old.area n (Retie.next n κ fees) k = Old.area n κ k := by
  ext i
  change ((Retie.next n κ fees).2.1.2 k).2.2.2.2 i.val = true ↔ _
  rw [Matching.retie_eq (n:=n) h fees]
  rfl

end Arc
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

