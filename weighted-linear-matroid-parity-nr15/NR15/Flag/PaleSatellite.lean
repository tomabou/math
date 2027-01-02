import NR15.Flag.PaleGate
import NR15.Flag.ClockPins
import NR15.Flag.PaleLayout
import NR15.Flag.MixUid
/-! The common portion of the two paths starts at position zero.
It has the same dimensions and number of stages in both frames. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

variable {z' : Slot y} (v : Lift p₀ p₁ u σ q z)

namespace Lift
include v g₀ a



open Ordered.Pale
local notation "core₀" => (NR15.Tier.Fold.Core p₀ q)
local notation "core₁" => (NR15.Tier.Fold.Core p₁ z)
local notation "sat₀" => (Body p₀ q \ core₀)
local notation "sat₁" => (Body p₁ z \ core₁)
local notation "g₀₀" => (gate p₀ q i)
local notation "g₁₁" => (gate p₁ z (σ i))

theorem gate_pin (m : i ∈ sat₀) (c : i ∈ Level.cell x g₀₀ j) :
    σ i ∈ Level.cell y g₁₁ (σ j) := by
  have b := v.same_gate p₀ p₁ g₀ a m
  have t := v.mapped_edge p₀ p₁ g₀ a m
  have r := limits m
  have s := limits t
  have q := v.corr p₀ p₁ g₀ a (d:=g₀₀-1) (e:=g₁₁-1)
    (by omega) (by omega) (by omega)
  have e₀ : g₀₀-1+1 = g₀₀ := by omega
  have e₁ : g₁₁-1+1 = g₁₁ := by omega
  have p := q.children i (Set.mem_toFinset.mpr (continues m).1) j
    (by dsimp only;rw [e₀];exact c.2)
  exact ⟨next_depth t,by dsimp only at p;rw [e₁] at p; exact p⟩

theorem satellite (m : i ∈ sat₀) :
    Satellite p₁ z (σ i) ↔ Satellite p₀ q i := by
  constructor
  · intro h
    obtain ⟨j,c₀⟩ := (Level.layers p₀.own p₀.order _).covers i (next_depth m)
    have e := Level.separate (v.gate_pin p₀ p₁ g₀ a m c₀) h.2
    have y : j ∈ Body p₀ q := in_body.mpr (within p₀
      (in_body.mp (mem_sdiff.mp m).1) c₀ (limits m).1.le
      (((Level.layers p₀.own p₀.order _).tree j ⟨_,c₀⟩).here))
    exact ⟨m,(v.inj p₀ p₁ g₀ a y (mem_sdiff.mp m).1 e) ▸ c₀⟩
  intro h
  exact ⟨v.mapped_edge p₀ p₁ g₀ a m,v.gate_pin p₀ p₁ g₀ a m h.2⟩

variable {I : Ids} (layout : Layout p₀ q I)
include layout
theorem ordered_map :
    Layout p₁ z (Mix.applyIds u.1 I) := by
  let J := Mix.applyIds u.1 I
  have h (r : Fin I.1) :
      ∃ i, Satellite p₀ q i ∧ I.2 r.val = i.val ∧ J.2 r.val = (σ i).val := by
    obtain ⟨i,z,t⟩ := layout.hit r
    exact ⟨i,z,t,(Mix.applyIds_at r.isLt).trans ((congrArg u.1 t).trans
      (a.names _ (v.survives p₀ p₁ g₀ a (mem_sdiff.mp z.1).1)))⟩
  constructor
  · intro r
    obtain ⟨i,l,_,e⟩ := h r
    exact ⟨_,(v.satellite p₀ p₁ g₀ a l.1).mpr l,e⟩
  · intro j t
    have m := t.1
    rw [← v.relocate_edge p₀ p₁ g₀ a] at m
    obtain ⟨i,e,rfl⟩ := mem_image.mp m
    obtain ⟨r,l⟩ := layout.all i ((v.satellite p₀ p₁ g₀ a e).mp t)
    refine ⟨r,?_⟩
    rw [Mix.applyIds_at r.isLt,l,a.names i (v.survives p₀ p₁ g₀ a (mem_sdiff.mp e).1)]
  · intro r l e
    obtain ⟨i,m,c,g⟩ := h r
    obtain ⟨j,n,d,w⟩ := h l
    have u := v.inj p₀ p₁ g₀ a (mem_sdiff.mp m.1).1 (mem_sdiff.mp n.1).1
      (Fin.ext (g.symm.trans (e.trans w)))
    exact layout.inj _ _ (c.trans ((congrArg Fin.val u).trans d.symm))
  intro r l e i j a₁ a₂
  obtain ⟨i',m,c,g⟩ := h r
  obtain ⟨j',n,d,w⟩ := h l
  have b := layout.sorted _ _ e _ _ c d
  rw [show i = σ i' from Fin.ext (a₁.symm.trans g),show j = σ j' from Fin.ext (a₂.symm.trans w)]
  have := v.same_gate p₀ p₁ g₀ a m.1
  have := v.same_gate p₀ p₁ g₀ a n.1
  omega

end Lift
end NR15.Flag.Aux.Ridge
