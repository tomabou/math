import NR15.Shoal.Desk
import NR15.Shoal.Small
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shoal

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

theorem linked (e : Exposed n d z u) (i j : Fin n) :
    members n (Repair.printed z).2.1 ((Repair.printed z).2.1 i.val) j.val = true ↔
      j ∈ cell u i := by
  rw [members,tab_in _ _ j.isLt,decide_eq_true_eq,e.proper i,e.proper j,e.owner,Fin.val_inj]
  rfl

theorem active_slot (e : Exposed n d z u) (b : (Repair.printed z).2.1 i.val = k) :
    widthSet n (members n (Repair.printed z).2.1 k) = (cell u i).toFinset := by
  rw [← b]
  ext j
  simp only [widthSet,mem_filter,mem_univ,true_and,Set.mem_toFinset,linked e]

theorem active_height (e : Exposed n d z u)
    {lit : Mem Bool} (y : (fun i : Fin n => lit i.val) = shade n z) (i : Fin n) :
    heightSet n (members n (Repair.printed z).2.1 ((Repair.printed z).2.1 i.val)) lit =
    ((cell u i).toFinset.filter fun j => j.val < d) := by
  ext j
  have t : lit j.val = decide (j.val < d) := by
    refine (congrFun y j).trans ?_
    rw [shade,e.rows]
    simp [Skew.Hubs.side]
  simp only [heightSet,mem_filter,mem_univ,true_and,Set.mem_toFinset,linked e,t,decide_eq_true_eq]

theorem seen (e : Exposed n d z u)
    (v : Bounded P u (hits a s.input.old s.input.next) W s.cap)
    (d₀ : P.2.1 = d)
    (g : s.heads = (Repair.printed z).2.1)
    (y : (fun i : Fin n => s.raw.2.1 i.val) = shade n z) : exposedPairs s a := by
  intro i h
  have t : i ∈ chosen p s.input.old ∆ chosen p s.input.next := by
    by_contra q
    have f := Raise.change_bit s.input i
    rw [ite_eq_right q] at f
    omega
  refine ⟨false,?_⟩
  rw [g,active_height e y,← d₀]
  exact (v _ (here i false t)).2


end NR15.Shoal
