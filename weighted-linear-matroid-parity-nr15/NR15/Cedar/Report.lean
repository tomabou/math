import NR15.Cedar.Distinct
import NR15.Cedar.Store
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
theorem dist_archive (a : Branched.Full A w L J S l (surface y v c) d₀)
    (b : Rounds.Summed (depot y v c)) (d : Certified y.width y)
    (g : ∀ [NeZero y.width], Distinct y.width y.tape) :
    Cedar.Unique (depot y v c) := by
  intro n hz w₀
  change y.width = n at w₀
  rw [w₀] at d
  have u : Rapid.Good n (unroll (depot y v c)) := by
    rw [← w₀]
    exact a.reader_ready b
  let y' := proxy y.table (initialArchive (depot y v c))
  have s : Sorted n y'.tape := collected u.size
  have t : Cedar.Legal n y'.tape := original a w₀
  have v' : Agree n y.tape y'.tape y.count y'.count :=
    fun i => (played w₀ i).symm.trans (extracted u i).symm
  have t₀ := twin d.sorted d.legal s t v' (fun _ => rfl)
  haveI : NeZero y.width := ⟨fun h => hz.out (w₀.symm.trans h)⟩
  exact t₀.distinct (w₀ ▸ g)


end NR15.Cedar
