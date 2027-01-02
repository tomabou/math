import NR15.Ledge.Route
import NR15.Quay.Land
import NR15.Delta.Common
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay



open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}
variable {B : I → Mem ℕ} {U : I → ℕ}

open NR15.Boat NR15.Root.High.Logbook
variable {q : Run x} {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}


open NR15.Shore NR15.Tangent
set_option maxHeartbeats 1800000
set_option quotPrecheck false
open NR53.Phys.Bands NR53.Wedge.Spin NR15.Canopy NR53.Branched.Refill
namespace OriginMap
variable (z : OriginMap a.q)
local notation "wo" => wide₀ x
local notation "wn" => wide₁ x
local notation "where₀" => tree₀ x
local notation "arr" => peeled x
variable {i j : Fin (wide₁ x)} {l : ℕ}
include z

local notation "fp" => groundTape x
local notation "gw" => Jetty.Gap (peeled x) (rowBits wo (rank₀ x)) (· ∈ z.hit)
local notation "pay₀" => Review.tollAt a.q.u.owner a.q.z.hit
local notation "P₀" => Old.area wo (peeled x)
local notation "P₁" => Old.area wn (groundTape x)
local notation "end₁" => Prod.fst (Prod.snd (Run.out (Return.q a)))

open NR15.Ledge
variable {σ : Fin (wide₀ x) → Fin (wide₁ x)} {log : NR15.Flag.Aux.Log}
local notation "chg" => (Review.tollAt a.q.u.owner a.q.z.hit ∘ σ)
local notation "mx" => (fun r : Fin (wide₁ x) => key r.val)
local notation "use₀" => ((fun r : Fin (wide₁ x) => key r.val) ∘ σ)
local notation "ge" => Exact arr (rank₀ x) z.hit chg use₀
local notation "home" => ∀ i, σ (z.e i) = i
local notation "free" => ∀ i, log.1 (z.e i).val = i.val
local notation "final₁" => Prod.fst (Prod.snd (Return.board a))


theorem crossing (pf : Proof a key fare) (p : home) :
    Route z.e arr end₁ final₁ (rank₀ x) z.hit chg use₀ mx := by
  refine ⟨z.record.1.marked,?_,?_,fun i => by simp only [Function.comp_apply,p],pf.common⟩
  · intro l h v i m j t
    rw [z.gate.zone l h] at m t
    obtain ⟨i,m,rfl⟩ := m
    obtain ⟨j,t,rfl⟩ := t
    simp only [Function.comp_apply,p]
    exact z.tariff h v (by rw [z.gate.zone l h]; exact ⟨_,m,rfl⟩)
      (by rw [z.gate.zone l h]; exact ⟨_,t,rfl⟩)
  · rintro l h i m ⟨j,o,r⟩
    rw [z.gate.zone l h] at m
    obtain ⟨i,_,rfl⟩ := m
    simp only [Function.comp_apply,p] at r
    obtain ⟨t,y,_⟩ := z.land r
    exact ⟨t,y⟩

theorem reaches (pf : Proof a key fare) (p : home) (v : ge log) (b₀ : Open wo arr log l)
    (w : z.e i ∈ P₀ l) : 3 < Level.depth (tree₀ x) (z.e i).val ∧
    3 ≤ key i.val ∧
    leafPrice wo where₀ (z.e i) = leafValues wn a.q.out.1 i ∧
    ∀ k, a.q.G i k = (1 : Matrix (Fin wn) (Fin wn) F) i k := by
  obtain ⟨b,⟨j,o,r⟩,g⟩ := (z.crossing pf p).all_good v b₀ w
  simp only [Function.comp_apply,p] at g r
  obtain ⟨_,_,y⟩ := z.land r
  refine ⟨?_,(Nat.le_add_left _ _).trans g,y _ w⟩
  rw [←z.record.1.height,←up w b₀.1]
  exact lt_of_lt_of_le b (Nat.le_add_left _ _)

end OriginMap
end NR15.Bay
