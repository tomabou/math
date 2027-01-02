import NR15.Tier.CmStorm
import NR15.Tier.CjStorm
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby
open NR53 Finset Skew Skew.Hubs Wedge Phys Front
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle Veil Veil.Release
open NR53.Branched NR53.Branched.Refill NR53.Branched.Restart
open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open Phys.Reader
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n h k : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {a : Layout p S n} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {s : S ⊆ S₀} {c d : Upper (Fin n)} {α β : Spin.Structure (Fin n)}
    {f ρ φ : Fin n → Fin n} {π q τ σ η : Fin n → ℤ}
    {Q : FamilyOut F (Fin n)}
    {E A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {δ l l' : ℤ} {j i : Fin n} {P : Set (Fin n)}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Wedge.Recover NR53.Wedge.Spin.Deferred.Ledger
variable [NeZero n] {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U} {R : Hubs D H}
    {Y : H → FamilyOut F (Fin n)} {x y : Cabinet F} {v : Grid F}
    {B K₀ : Matrix (Fin n) (Fin n) F}
    {M₀ : (Fin n → F) →ₗ[F] (Fin n → F)}
    {G : Wedge.Form F (Fin n → F)} {m : Menu n}


variable {κ : Replace.Packet F} {M₁ : ℕ} 
    {Y' : Grid F} {X : Depot F} {b : Mem ℕ} {g : Mem Bool}
    {K₁ : Matrix (Fin n) (Fin n) F} {M₁' : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR53.Front.Look
variable {rows : ℕ}


open NR53.Wedge.Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {V₀ : Grid F} {names : Mem ℕ} {virtual : Mem Bool}
    {P₀ P₁ P₂ : FamilyOut F (Fin n)}
    {A₁ A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {ζ : Upper (Fin n)} {N : Wedge.Form F (Fin n → F)}

open NR15.Root.Weave NR53.Wedge.Spin.Fold

open NR15.Root NR15.Root.Needles NR53.Postorder.Split


open NR15.Watch NR53.Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Prefixes
variable {ν : Fin n → Prop} {χ : Fin n → Bool}
    {M N₀ H₀ t₀ b₀ : ℕ} {D₀ : Postorder.Split.Table}


open Nested.Cut
variable {lit : Mem Bool} {a₀ W : ℕ} {w₀ : Set (Fin n) → Prop}
open Pinnacle.Express Pinnacle.Express.Arc
variable {rel : Fin n → Fin n → Prop} {Δ : Set (Fin n)} {gate : Set (Fin n) → Prop}
namespace Docket
variable (t : Docket a c f μ π σ rows y V₀ names virtual B
      d Q A₁ G ζ P₁ E q P₂ A₂ N)
include t


set_option maxHeartbeats 2600000 in
theorem hear
    (y₀ : Finished a c e f π σ rows y v B)
    (o : Origin c κ a e f ρ π σ M₁)
    (z : c.Lasting ρ σ) (l : Mixed.Spacious c)
    (pa : Partners a c μ)
    (a₁ : Charted n κ (rowBits n rows) y)
    (w : Wide n κ)
    (e₀ : leafPrice n y = π)
    (old : Upper.Kept (orderTag n κ).Known true 0 c ρ π τ (signs (rowBits n rows)) P₀ A₀)
    (count : κ.1 = c.nodes) (ripe : Ripe c)
    (down : ∀ L U, L ⊆ U → gate U → gate L)
    (safe : ∀ L, gate L → Disjoint L c.hidden)
    (seen : Gated κ π B rel Δ gate) :
    Gated (report n rows y).1 π B rel Δ gate ∧
    ∀ i, Pinnacle.Express.due n (report n rows y).1 gate i ≤ Pinnacle.Express.due n κ gate i := by
  have j : Approved (menu a c π (leafPrice n y) σ) f μ (leafPrice n y)
      (Front.paint n y.1.1) c.zone := by
    rw [y₀.last.paint]
    exact approved pa y₀.last.charges o.labels o.even z l
  obtain ⟨K,M,g,u⟩ := t.transcript
  have b₀ := charted_raw g y₀.source y₀.last.levels
  have a₂ := g.kept
  rw [e₀,color_of y₀.source.size] at a₂
  have fit : FitsInside d.full A₁ B := by
    rw [← t.physical]
    exact g.kept.clean.build.surface u.blank
  obtain ⟨a₃,first,_⟩ := seen.raw a₁ b₀ old a₂ fit count g.count ripe
  have q₀ := Matching.raw_wide a₁ b₀ w
  have r := t.served.shaved
  obtain ⟨xs,h₁,h₂⟩ := Matching.folded r.trace q₀
  obtain ⟨a₄,second⟩ := Record.folded h₁ b₀.tape h₂ a₃
  obtain ⟨one,y₁⟩ := Matching.wide_still g j q₀
  let k₀ := (Observed.stack n y).1
  let fees := (Observed.stack n y).2.2
  have eq : Actual.Gauge.rawFee n fees = π := (funext y₁).trans e₀
  have blank : Blank ζ.full G := fun i j b => u.blank i j (r.change.shape.cross b)
  have phys : Spin.physical (forestForm G E) = B := by
    rw [r.stored G,one,transport_one,t.physical]
  have pre := r.tape
  have post := t.served.renewed
  have s₀ := (Needles.straight pre r.ripe r.length).1
  have s₁ := (Needles.straight post.tape r.ripe post.length).1
  rw [← phys,← eq] at a₄
  have fin := a₄.retie s₀ (fees:=fees) s₁ pre r.length (fun _ => rfl)
    (Retie.sign_odd _) r.lower.uniform blank down (fun _ _ b => by rw [t.hidden]; exact safe _ b)
  rw [phys,eq] at fin
  refine ⟨fin,?_⟩
  intro i
  refine le_trans ?_ ((second i).trans (first i))
  change Pinnacle.Express.due n (Retie.next n k₀ fees) gate i ≤ Pinnacle.Express.due n k₀ gate i
  unfold Pinnacle.Express.due
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k h
  have x : k < k₀.1 := Finset.mem_range.mp h
  rw [Arc.area x fees,Matching.retie_eq (n:=n) x fees]

end Docket
end NR15.Flag.Lobby

