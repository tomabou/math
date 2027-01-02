import NR53.PageBudget
import NR53.RibbonReady
import NR53.PeelLicense

/-! A single input to the update stage. The color mask is retained from the search tableau before the basis change. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}

variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}
variable {m₀ : Bool} {t : Replace.Packet F}
open Postorder
variable {D Y : Postorder.Job F} {g₀ : Fin n ≃ Fin D.width} {u₀ : Fin n ≃ Fin Y.width}
  {Z W : List (Fin n)} {cut len : ℕ → ℕ} {lag : Grid ℤ}
open Postorder.Split
variable {ι : Type*} {δ : ℝ} {Y₀ : Sheet F}

def normInput (y : Sheet F) : ArchiveIn F :=
  let b := normalized y.1 y.2.2
  ((y.2.1,b.1),b.2)

def press (y : Sheet F) : Tableau F × Replace.Packet F :=
  (replace (normInput y).1,(compileJob (normInput y)).refreshed)

def PressOK (y : Sheet F) : Prop :=
  let t := normInput y
  let d := y.1.1.1.1.1.2
  Sized t.1 d ∧ ∃ U, Pages.ValidInput y.2.2.1.2.1 (compileJob t) U ∧
    (Bands.rowSet (compileJob t).width y.2.2.1.2.1).card = d ∧ U.length ≤ 2*d

set_option maxHeartbeats 1700000 in
theorem pressOK (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (c : Masks u K T) (e : Tight A w L J S K T) :
    PressOK (sheet r p z v l u x) := by
  obtain ⟨τ,h,q⟩ := normalized_license a₀ c e
  obtain ⟨⟨G,vs,t,w⟩,m⟩ := original_color a₀ b₀
  obtain ⟨ws,u₀,r₀,y⟩ := w.filtered t h.2.2.2.1
  refine ⟨h.1.size c e, (layout τ).order (J ∆ K), ⟨q,?_,?_⟩,m,h.1.realChanges c e⟩
  · exact Bands.move_bound (t₀:=(normalized z x).2) ⟨G,ws,u₀,r₀,y⟩ rfl rfl rfl
  exact (Reduce.Peel.initial_pad z).clean x

end NR53.Branched.Restart
