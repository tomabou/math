import NR15.Bar.Make
import NR15.Tier.ArPlan
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Firth

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]
variable {out : Raise.Done F} {z' : Cabinet F} {u' : Bank.Old F n}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ν₀ : Reprice.Task (Ordinary.Name p S) n}
  {V : Grid F}

open NR53.Phys.Bands NR53.Phys.Reader.Collect NR53.Branched.Reduce NR53.Branched.Rescan.Period
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Contacts.Remap NR53.Branched.Refill
variable {f g : Replace.Packet F} {μ : Fin n → Prop} {Q : ℕ} {grid : Grid F}


open NR53.Postorder.Split.Pages.LocalPath

theorem visits {x₀ : Postorder.Job F} {lit : Mem Bool} {U : List (Fin x₀.width)}
    (v : OpenInput lit x₀ U)
    (s₀ : Stature x₀.width (colors x₀.width lit) H R x₀.1) [NeZero x₀.width]
    (y : Fin x₀.width → Prop) :
    Hull.HeightBound x₀.1 (update lit x₀).1 y (4*H+5+R) := by
  intro i
  have a := (outline v.compact).proper
  have b := once_plan v
  have p (k) (e : k < (update lit x₀).1.1) :
      Runs.tip (update lit x₀).1 k = finalPos (build lit x₀) k := by
    change k < (table (build lit x₀)).1 at e
    change cut (table (build lit x₀)) (k+1) - 1 = _
    rw [final_next a b e]; rfl
  obtain ⟨g,r₀⟩ := v.result.1.runs
  apply le_trans _ (reach_bound v s₀ i)
  apply card_le_card_of_injOn (finalPos (build lit x₀))
  · intro k w
    obtain ⟨t,_,m⟩ := mem_filter.mp w
    have l := mem_range.mp t
    have u : finalPos (build lit x₀) k < x₀.count := r₀.top l
    rw [p k l] at m
    exact mem_filter.mpr ⟨mem_range.mpr u,u,m,k,l,rfl⟩
  intro k p l q e
  rcases lt_trichotomy k l with t|t|t
  · exact ((final_strict a b t (mem_range.mp (mem_filter.mp q).1)).ne e).elim
  · exact t
  exact ((final_strict a b t (mem_range.mp (mem_filter.mp p).1)).ne e.symm).elim


end NR15.Firth
