import NR53.InitLabPeriodStationed
import NR53.InitLabPeriodOne

/-! A full numerical unit preserves the directory and its remaining allowance. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Phys.Reader Wedge.Recover
open scoped Classical
variable {F G U : Type} [Field F] [DecidableEq F] {n m H d t N : ℕ}
  {i j a k : Fin n} {L K : Set (Fin n)} {s p π r : Fin n → ℤ}
  {u g z z' : Fin n → Pile F} {B : Plate F n} {P : FamilyOut F (Fin n)}
  {γ : Fin n → Bool} {root : Fin n → Fin n} {c : Stock F} {t₁ : Palette n m}
  {A : Tagged F (Fin n) (Fin m)} {α : Fin n → Fin m → Prop}
  {μ ρ : Fin n → ℕ} {σ τ : Fin n → Set (Fin n) → Prop}
  {x y : Cabinet F}
variable [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ G}
  {S : Set G} {pieces : G → FamilyOut F (Fin n)}
variable {π' : Fin n → ℤ} {M : Set (Fin n)}
open Ordinary Recovery.Extract Substitute.Pool
variable {r₀ : ℕ} {q : Selection r₀} {ℓ : Layout m q n} {b : Addr}
  {u₀ : Mem ℕ} {y₀ : Tableau F} {D : ℕ}
open Packing Tables Phys.Bands.Level Matrix
variable {l : IndexStack F} {a₀ : Tables} {C : Matrix (Fin n) (Fin n) F}
  {f : Fin n → Prop} {I : Type*} {T₀ : I → ℝ}
variable {old : Cabinet F} {z₀ : Depot F} {stepCount : ℕ}

theorem Stationed.advance [Fintype G]
    (v : Stationed c b α D d H t N ρ old (start z₀ 0))
    (h : Stacked R (start z₀ 0) pieces)
    (port : Portals R (start z₀ stepCount) pieces f root)
    (inj : Function.Injective R.tip)
    (f₀ : ∀ i ∈ protectedAxes f root, (z₀.2 i.val).1 = 0)
    (pos : 0 < D) (u : t+2*stepCount < D+2) :
    Stationed c b α D d H (t+2*stepCount) N ρ old (start (moved z₀ stepCount) 0) := by
  have j := Front.walk port.stack
  have k := (j.fixed_gates port).1
  obtain ⟨_,_,_,_,_,_,_,a,_⟩ := j.portals port inj
  have z (i : Fin n) (p : (run z₀ stepCount).1.1.1.1.2.2.2 i.val ≠ 0) :
      ((run z₀ stepCount).2 i.val).1 = 0 := by
    have fi : f i := Classical.byContradiction fun e =>
      p ((a.stack.root.data.input i).trans (a.gates.offGate i e))
    have v : i ∈ protectedAxes f root := ⟨i,fi,Or.inl rfl⟩
    exact (congrArg Prod.fst (k _ v (f₀ _ v))).trans (f₀ _ v)
  obtain ⟨lock,frames⟩ := v.clock.move pos h u
  have b₀ : Arranged n c (start z₀ stepCount) := v.order
  have o := b₀.walk j
  have s := j.sums v.sums
  have e := v.partition.move_arranged v.clock v.order pos h u a.stack.root.data.length z
  obtain ⟨g,p⟩ := walk_sides j
  have g' : Stock.columns n (start (moved z₀ stepCount) 0) =
      Stock.columns n (start z₀ 0) := g
  have p' : Front.paint n (start (moved z₀ stepCount) 0).1.1 =
      Front.paint n (start z₀ 0).1.1 := p
  refine ⟨?_,?_,lock,o,s,v.ids,v.prior.still frames,?_⟩
  · rw [g'];exact v.labels
  · rw [g',p'];exact e
  rw [g']
  exact Sheltered.move v.clearance v.clock pos h u

end NR53.Branched.Rescan.Period
