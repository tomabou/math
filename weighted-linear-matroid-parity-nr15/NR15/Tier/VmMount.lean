import NR15.Tier.VlMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}

open Spin.Fold
variable {xs ys ws : List (Slip F (Fin n))} {a₀ b₀ : Slip F (Fin n)} {η : Replace.Packet F}

open Actual.Gauge Spin.Deferred.Nested
variable {ρ ψ : Fin n → Fin n} {R₀ : Reduce.Peel.State F} {fees : Mem ℤ} {m : Menu n}
  {J K G : Matrix (Fin n) (Fin n) F} {A : (Fin n → F) →ₗ[F] (Fin n → F)}


theorem mix_idle (u : Fold.Partners ρ xs) (a : ∀ c ∈ xs, i ∉ c.domain) :
    totalMix ρ xs i = (1,0) ∧ changeBy xs i = 0 := by
  apply Mixed.untouched (L:={j | i ≠ j}) _ u (by simp)
  intro c h
  refine ⟨by rw [(u c h).1];simp,?_⟩
  intro j g e
  exact a c h (e.symm ▸ g)

theorem mix_peer (u : Fold.Partners ρ xs) (a : ∀ c ∈ xs, i ∉ c.domain) (v : ρ j = i) :
    ∀ c ∈ xs, j ∉ c.domain := by
  intro c h g
  obtain ⟨q,_,t⟩ := u c h
  apply a c h
  rw [q] at g ⊢
  rw [← v]
  rcases Set.mem_insert_iff.mp g with rfl|r
  · simp
  rw [show j = ρ c.center from r,t]
  simp

structure Rests (G : Matrix (Fin n) (Fin n) F) (i : Fin n) : Prop where
  row : ∀ j, G i j = (1 : Matrix (Fin n) (Fin n) F) i j
  col : ∀ j, G j i = (1 : Matrix (Fin n) (Fin n) F) j i

theorem still_rows (u : Fold.Partners ρ xs) (a : ∀ c ∈ xs, i ∉ c.domain) :
    Rests (byPair ρ (totalMix ρ xs)) i := by
  have r (k) (g : ∀ c ∈ xs, k ∉ c.domain) (j : Fin n) :
      byPair ρ (totalMix ρ xs) k j = (1 : Matrix (Fin n) (Fin n) F) k j := by
    have x := (mix_idle u g).1
    simp [byPair,x,Matrix.one_apply,axis,Pi.single_apply,eq_comm]
  refine ⟨r _ a,fun j => ?_⟩
  by_cases e : ρ j = i
  · exact r _ (mix_peer u a e) _
  by_cases g : j = i
  · exact r _ (g.symm ▸ a) _
  simp [byPair,Matrix.one_apply,axis,Pi.single_apply,Ne.symm e,Ne.symm g,g]

theorem idle_trim (r : Admissible ψ ρ π q γ)
    (tape : Upper.Kept (orderTag n κ).Known false 0 γ ψ π p q P A₀)
    (l : κ.1 = γ.nodes) (odd : ∀ i, q i % 2 = 1) (fee : ∀ i, π i = fees i.val)
    (b : Charted n κ χ y) (w : Safe n κ d₀) (h : 0 < d₀ i) :
    Rests (axisChange ρ (trim n κ fees).2.1) i ∧ rawFee n (trim n κ fees).2.2 i = π i := by
  obtain ⟨xs,k,_,u,Y,Q,v,t,pa⟩ := Mixed.forest tape odd
  have left := r.along t
  have path := Reduce.stack u (l.trans k.symm)
  have d := v.partners left.large left.swaps
  have f : Reduce.Peel.Gathers ρ (Spin.Fold.fold xs) π (trim n κ fees) :=
    Reduce.Peel.gather path d (fun i => (fee i).symm)
  have c : axisChange ρ (trim n κ fees).2.1 =
      byPair ρ (totalMix ρ (twos (Spin.Fold.fold xs))) :=
    congrArg (byPair ρ) (funext fun j => (f.2.1 j).1)
  have m := fun a e => w.still b u h (a₀:=a) e
  rw [c]
  exact ⟨still_rows d m,(f.2.2 i).trans (by rw [posted,(mix_idle d m).2,add_zero])⟩

theorem idle (g : Printed m ψ X y J A γ P A₀)
    (h : Approved m ψ ρ (leafPrice n y) (Front.paint n y.1.1) X)
    (b : Charted n (logbook y) χ y) (w : Safe n (logbook y) d₀) (t : 0 < d₀ i) :
    Rests (axisChange ρ (Observed.stack n y).2.1) i ∧
      rawFee n (Observed.stack n y).2.2 i = leafPrice n y i := by
  rw [observed_eq]
  exact idle_trim (h.of_matches g.leaves g.zone.subset) g.kept g.count
    (Retie.sign_odd (shade n y)) (fun i => (pad_axis _ _ i).symm) b w t

end Prefixes
end NR53.Repair.Actual.Middle.Veil
