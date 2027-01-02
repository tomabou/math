import NR53.LapwingRestoreMask
import NR53.LapwingShelfSetup
import NR53.InitLabPeriodCompactStock
import NR53.InitLabPeriodCurrent

/-! Only one earlier head is needed on each axis, including the vacant default outside the width. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open NR53.Branched NR53.Branched.UpperFile NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Crop
variable {V : Type} [Fintype V] {n k : ℕ} {B : Base V n} {D : V → Act F n}
  {v : Log F} {e : Fin x.width ↪ Fin n}
  
open Phys Refill Rescan.Period Recovery.Extract
open scoped Classical symmDiff
variable [DecidableEq V] {m d h : ℕ} {S U : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {sub : U ⊆ S} {z : Restart.Labels} {root' : Fin x.width → Fin x.width}
  {M : Mem (Pile F)} {D₀ : ℕ} {len : Mem ℕ}
  {o : Atlas F V n d m} {K : Mat F d m} {costs : Fin m → ℤ} {L : Prices d h}
  {J J₀ : Selection m}
  {g : Fin (z.width x.bitAt) ↪ Fin x.width}
  {τ' : Reprice.Task (Ordinary.Name m U) (z.width x.bitAt)}
  {φ : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {a : Upper (Fin (z.width x.bitAt))} {Q : FamilyOut F (Fin (z.width x.bitAt))}
  {G : Ext F (Fin (z.width x.bitAt) → F) ≃ₗ[F] Ext F (Fin (z.width x.bitAt) → F)}
  {f : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {T : Fin (z.width x.bitAt) → FamilyOut F (Fin (z.width x.bitAt))}
open NR53.Branched.Rescan.Period.Bound Substitute.Pool Ordinary
variable {answer : Answer} {opt : ℕ × ℕ × Bool} {rank maxH width span tick N : ℕ}
  {head : Mem ℕ} {b₀ : Addr} {lit : Mem Bool}
variable {y₁ : Reentry F}
open Phys.Reader Phys.Reader.Collect Phys.Bands.Level Packing Recovery NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Cabinet F} {r₁ η c₁ : ℕ} {stack : IndexStack F}
  {addr : Addr} {board₀ : Flip.Board F} {C₁ : Matrix (Fin n) (Fin n) F}
  {D₁ H₁ : ℕ} {s₀ : Fin n → ℤ} {R₁ : Region} {ν : V → R₁.H} {d₀ : V → ℕ}
  {e₁ : Fin y₁.width ↪ Fin n} {X : Upper (Fin y₁.width)}
  {φ₁ : Fin y₁.width → Fin y₁.width} {q₁ : Fin y₁.width → ℤ}
  {σ₁ : Reprice.Task (Ordinary.Name m (chosen d answer.2)) y₁.width}
  {P₂ : FamilyOut F (Fin y₁.width)}
  {G₁ : Ext F (Fin y₁.width → F) ≃ₗ[F] Ext F (Fin y₁.width → F)}
  {C₂ : Form F (Fin y₁.width → F)} {δ : ℝ} {solver : Code F (Blocks.Task F) IDs}
open Circuit Elim
variable {d₂ : Desk F} {out : Returned F}
  {t₁ : Fin y₁.width → Bool} {p₁ : Fin y₁.width → ℤ}
variable {changes : Selection m} {Z₁ : List (Fin y₁.width)} {old bits : Mem Bool}
open Restitch
variable {sl : Slim.Start F} {ii : ℕ} {tab₀ : Tables}
  {z₃ : Rescan.State F} {N₀ : ℕ} {a₃ : Rescan.Settings}

def accessDepth (x : Cabinet F) (tab₀ : Tables) (i : ℕ) : ℕ :=
  (x.2 i).2.1-tab₀.depths i

def saveStack (x : Cabinet F) (tab₀ : Tables) (sl : Slim.Start F) : IndexStack F :=
  thaw sl (accessDepth x tab₀)

theorem rebuild_empty (x : Refill.File F) (p t : ℕ) (tip : Mem ℕ) (e : x.width ≤ ii) :
    (Restitch.run x p tip t).2.2.1 ii = fun _ => vacantSlot := by
  cases t with
  | zero =>
    change (IndexStack.seed F x.width p x.root tip).2.1 ii = _
    simp only [IndexStack.seed,IndexStack.extend,tab_out _ _ e]
  | succ t =>
    change (Restitch.Step.next ((x,t),Restitch.run x p tip t)).2.2.1 ii = _
    simp only [Restitch.Step.next,Restitch.Step.install,Restitch.Step.len,tab_out _ _ e]

theorem saveStack_head (a : Branched.Window.Access (Rescan.query a₃ z₃) sl) (i : ℕ) :
    let x := cabinet z₃
    let t := accessDepth x tab₀ i
    let u := saveStack x tab₀ sl
    (u.2.1 i t).head = (z₃.2.2.2.1 i t).head := by
  intro x t u
  have b : z₃.2.2 = rebuild sl.1.1.1.1 sl.2.1 sl.2.2 := a.stack
  rw [b]
  by_cases hi : i < sl.1.1.1.1.width
  · have f : t ≤ Refill.Fast.depth sl.1.1.1.1 i sl.1.1.1.1.count :=
      (Nat.sub_le _ _).trans_eq (a.level hi)
    exact cold_head (M:=accessDepth x tab₀) a.fits hi f
  change ((cold sl (accessDepth x tab₀)).2 i t).head = _
  rw [cold,Bound.marks,Restitch.rebuild,rebuild_empty _ _ _ _ (le_of_not_gt hi)]
  dsimp only
  rw [tab_out _ _ (show (Slim.build sl).1.file.width ≤ i from le_of_not_gt hi)]

/-! The recovered solver input is unchanged when only the required slot heads are present. -/
def Desk.withStack (d : Desk F) (s : IndexStack F) : Desk F :=
  (d.1,d.2.1,d.2.2.1,s,d.index)

theorem Desk.withStack_task
    (h : ∀ i, (d₂.withStack stack).room i = d₂.room i) :
    (d₂.withStack stack).task = d₂.task := by
  have e : (d₂.withStack stack).visit = d₂.visit := by
    funext i
    rw [Desk.visit,h]
    rfl
  rw [Desk.task,e]
  rfl

theorem Desk.thawed (a : Branched.Window.Access (Rescan.query a₃ z₃) sl) :
    let x := cabinet z₃
    let d₂ := atEnd r₁ m x z₃.2.2 tab₀ v y₁
    let cs := saveStack x tab₀ sl
    (d₂.withStack cs).task = d₂.task := by
  intro x d₂ cs
  have b : z₃.2.2 = Restitch.rebuild sl.1.1.1.1 sl.2.1 sl.2.2 := a.stack
  apply Desk.withStack_task
  intro i
  change ((2*r₁+1,m),(cs.2.1 i (accessDepth x tab₀ i)).head,cs.2.2) =
    ((2*r₁+1,m),(z₃.2.2.2.1 i (accessDepth x tab₀ i)).head,z₃.2.2.2.2)
  have t := saveStack_head (tab₀:=tab₀) a i
  change (cs.2.1 i (accessDepth x tab₀ i)).head = (z₃.2.2.2.1 i (accessDepth x tab₀ i)).head at t
  rw [t]
  have h := congrArg (fun l : IndexStack F => l.2.2) b.symm
  change cs.2.2 = z₃.2.2.2.2 at h
  rw [h]

/-! Recover only the saved heads that the postprocessing program can address. -/
section
open Hidden
variable {I : Type*} {T₀ : I → ℝ} {Q₀ : I → ℕ}
  {xx : I → Desk F} {slots : I → Slim.Start F}
  {aa : I → Addr} {η₀ np rp NN : I → ℕ} {oldX : I → Cabinet F}
  {tables₀ : I → Tables} {boards₀ : I → Flip.Board F}

def Desk.blank (d : Desk F) := d.withStack (Restart.clearIndex F)

def Desk.lookup (d : Desk F) (i : ℕ) :=
  (d.2.2.1 i).2.1-d.index.depths i

def Desk.restore (d : Desk F) (s : Slim.Start F) :=
  d.withStack (thaw s d.lookup)

theorem Desk.restored_task (a : Branched.Window.Access (Rescan.query a₃ z₃) sl) :
    let d₂ := atEnd r₁ m (cabinet z₃) z₃.2.2 tab₀ v y₁
    (d₂.restore sl).task = d₂.task :=
  Desk.thawed a

theorem cold_clipped (l : Mem ℕ) (s : Slim.Start F) :
    cold s (tab 0 s.1.1.1.1.width l) = cold s l := by
  refine Prod.ext rfl ?_
  change Bound.marks (Slim.build s) _ = Bound.marks (Slim.build s) _
  funext i
  by_cases h : i < s.1.1.1.1.width
  · have a : i < (Slim.build s).1.file.width := h
    rw [Bound.marks,Bound.marks,tab_in _ _ a,tab_in _ _ a,tab_in _ _ h]
  have a : (Slim.build s).1.file.width ≤ i := le_of_not_gt h
  rw [Bound.marks,Bound.marks,tab_out _ _ a,tab_out _ _ a]

end

end NR53.Wedge.Spin.Deferred.Ledger
