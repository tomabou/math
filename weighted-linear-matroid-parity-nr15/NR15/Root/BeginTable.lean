import NR15.Root.TaxJob

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Begin
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur



variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {h : I → I} {ρ : I → ℕ} {φ : ℕ → I}
  {v : Port.View F} {B : Gate.Board} {D : Port.Factors F} {z : Carrier.Notes F}
  {R : Finset ℕ} {i j k l m n t b : ℕ} {mask : Mem Bool}
open Hall Pipe Display

def active (v : Port.View F) := tab false (Port.total v)
  (fun i => decide (Port.kind v i = 0))
def item (v : Port.View F) (b i : ℕ) :=
  Gate.place (0,false) (i,decide (i < Port.black v)) i 0 b
def table (v : Port.View F) (b : ℕ) :=
  Gate.board (Port.total v) (Port.total v) (active v)
    (tab Display.emptyPlace (Port.total v) (item v b))

theorem row : i ∈ Gate.rows (table v b) ↔ i < Port.total v ∧ Port.kind v i = 0 := by
  rw [Gate.row]
  change (i < Port.total v ∧ active v i = true) ↔ _
  refine and_congr_right fun w => ?_
  rw [active,tab_in _ _ w,decide_eq_true_eq]

theorem cols (v : Port.View F) (b : ℕ) : Gate.cols (table v b) = ∅ := by
  ext i
  rw [Gate.col]
  exact iff_of_false (fun ⟨p,q⟩ => (row.mp p).1.not_ge q) (notMem_empty _)

theorem right (p : i ∈ Gate.rows (table v b)) : (table v b).2.2 i = item v b i :=
  tab_in _ _ (row.mp p).1

theorem hue (p : i ∈ Gate.rows (table v b)) :
    Gate.hue (table v b) i = decide (i < Port.black v) := by
  rw [Gate.hue,right p]
  rfl
theorem charge : Cargo.charge (table v b) ≤ Port.black v := by
  have q : Cargo.darkRows (table v b) ⊆ range (Port.black v) := by
    intro i w
    obtain ⟨a,f⟩ := Cargo.row.mp w
    rw [hue a,decide_eq_true_eq] at f
    exact mem_range.mpr f
  simp only [Cargo.charge,Cargo.reserved,cols,filter_empty,image_empty,card_empty,add_zero]
  exact (card_le_card q).trans_eq (card_range _)

theorem exact_mask (a : Gate.Settled (table v b) D mask) :
    Gate.keep (table v b) mask = table v b := by
  have r : mask = active v := by
    ext i
    rw [Bool.eq_iff_iff,a i]
    constructor
    · intro e
      cases e with
      | source x => exact (Gate.row.mp x).2
      | step _ x => rw [cols] at x;exact False.elim (notMem_empty _ x)
    intro e
    have p : i < Port.total v := by
      by_contra! w
      rw [active,tab_out _ _ w] at e
      contradiction
    exact .source (Gate.row.mpr ⟨p,e⟩) p
  rw [r]
  rfl

structure Named (ι : I → ℕ) (χ : I → Bool) (U : Finset I) (v : Port.View F)
    (b : ℕ) (φ : ℕ → I) : Prop where
  pos : 0 < Port.total v
  extent : 0 < b
  inside : ∀ i ∈ Gate.rows (table v b), φ i ∈ U
  inverse : ∀ i ∈ Gate.rows (table v b), ι (φ i) = i
  paint : ∀ i ∈ Gate.rows (table v b), Gate.hue (table v b) i = χ (φ i)
  back : ∀ x ∈ U, ι x ∈ Gate.rows (table v b) ∧ φ (ι x) = x

def role (F : Type) (φ : ℕ → I) (i : ℕ) := Role.source (F:=F) (φ i)
variable (a : Named ι χ U v b φ)
include a
local notation "R₀" => Gate.rows (table v b)
theorem Named.uniq (p : i ∈ R₀) (q : j ∈ R₀) :
    φ i = φ j ↔ i = j :=
  ⟨fun h => (a.inverse _ p).symm.trans ((congrArg ι h).trans (a.inverse _ q)), by rintro rfl;rfl⟩
theorem Named.surface (e : Yard K h ∅) (d : Ranked h ρ) :
    Surface K h ρ ∅ U R₀ ∅ R₀ (role F φ) := by
  refine ⟨?_,by constructor <;> simp,exposed_all _ _ _ (empty_subset _),by simp⟩
  refine ⟨e,disjoint_empty_left _,empty_subset _,d,by simp [DP.Ordered],?_,?_,by simp,
    by simp,by simp,?_,by simp,by simp,by simp,by simp⟩
  · exact fun _ m => ⟨_,a.inside _ (mem_sdiff.mp m).1,rfl⟩
  · intro x p
    obtain ⟨w,u⟩ := a.back _ p
    exact ⟨ι x,mem_sdiff.mpr ⟨w,notMem_empty _⟩,by rw [role,u]⟩
  intro i p j q x
  left
  change Disjoint ({φ i} : Finset I) {φ j}
  exact disjoint_singleton.mpr (mt (a.uniq p q).mp x)

end NR15.Root.Board.Begin
