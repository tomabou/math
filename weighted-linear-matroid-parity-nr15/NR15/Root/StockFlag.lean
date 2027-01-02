import NR15.Root.StockBoot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port

def label (v : View F) (k : ℕ) := if k < total v then k else k-total v

def genuine (v : View F) (k : ℕ) : Bool :=
  decide (k < total v) || decide (kind v (label v k) = 2)

def markers (v : View F) (r : ℕ → Bool) :=
  Spine.picked (listBelow (2*total v)) (fun i => genuine v i && r i)

def Marked (v : View F) (id : Plain I Y → ℕ) (W : Finset I) (o : ∀ i,Y i)
    (rank : ∀ i,Y i → ℕ) (T : Finset (Axis I Y)) (r : ℕ → Bool) :=
  T ⊆ stock rank o o W ∧ ∀ x ∈ stock rank o o W, r (slot v id x) = true ↔ x ∈ T

variable (w : Setup M W o rank γ id v)
include w

theorem Setup.label_eq (u : x ∈ Board.stock rank o o W) :
    label v (slot v id x) = id (plainOf x) := by
  have p := w.foot u
  cases x <;> simp [label,slot,plainOf] at * <;> simp [p]

theorem Setup.real (u : x ∈ Board.stock rank o o W) :
    slot v id x < 2*total v ∧ genuine v (slot v id x) = true := by
  have q := w.foot u
  rw [genuine,w.label_eq u,w.kind _ (plain_present w.first u)]
  cases x
  · simp only [slot,plainOf,Sum.elim_inl,_root_.id] at q ⊢
    exact ⟨by omega,by simp [q]⟩
  simp only [slot,plainOf,Sum.elim_inr] at q ⊢
  exact ⟨by omega,by simp [Port.sort]⟩

theorem Setup.name {k : ℕ} (u : k < 2*total v) (p : genuine v k = true) :
    ∃ x ∈ Board.stock rank o o W, slot v id x = k := by
  by_cases h : k < total v
  · obtain ⟨j,y,rfl⟩ := w.bij.surjOn h
    exact ⟨.inl j,world_sub ((initial_world w.first).mpr ⟨_,y,rfl⟩),rfl⟩
  obtain ⟨j,y,d⟩ := w.bij.surjOn (show k-total v < total v by omega)
  simp only [genuine,label,h,decide_false,ite_false,Bool.false_or,decide_eq_true_eq,←d,w.kind _ y] at p
  rcases j with ((j|j)|⟨i,t⟩)
  · cases p
  · cases p
  exact ⟨.inr ⟨i,t⟩,in_stock.mpr (.inr (w.first i t y)),by
    simp only [slot,Sum.elim_inr]; omega⟩

theorem Setup.select {r : ℕ → Bool} (p : Marked v id W o rank T r) :
    Pointed (slot v id) T (markers v r) := by
  refine ⟨w.inj.mono p.1,?_⟩
  have e : T.image (slot v id) = (range (2*total v)).filter
      (fun i => (genuine v i && r i) = true) := by
    ext i
    constructor
    · intro z
      obtain ⟨x,h,rfl⟩ := mem_image.mp z
      obtain ⟨b,d⟩ := w.real (p.1 h)
      exact mem_filter.mpr ⟨mem_range.mpr b,Bool.and_eq_true_iff.mpr
        ⟨d,(p.2 _ (p.1 h)).mpr h⟩⟩
    intro t
    obtain ⟨u,y⟩ := mem_filter.mp t
    obtain ⟨q,m⟩ := Bool.and_eq_true_iff.mp y
    obtain ⟨x,z,rfl⟩ := w.name (mem_range.mp u) q
    exact mem_image_of_mem _ ((p.2 _ z).mp m)
  rw [e]
  exact Chain.take_lists (listed_below _) _

end NR15.Root.Board
