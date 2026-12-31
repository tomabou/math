import NR53.InitLabPeriodRoots
import NR53.InitLabPeriodMultiple

/-! The executable directory passes pay for their initial pointer vector and for every level that they visit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D r m N t k : ℕ}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
open Recovery Recovery.Labels Substitute Substitute.Pool
variable {δ β : ℝ} {p₀ : Recovery.Book.Solver F} {y₀ : Labels.Name (Recovery.Book F)}
  {v₀ : Mem F}
variable {z : WalkData F} {book : Recovery.Book F}
variable {a' : Partition n} {τ : Fin n → Fin n}
variable {c : Stock F} {C₀ : ℕ}
variable {x : Cabinet F} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))} {Ω : Form F (Fin n → F)}
namespace Stock

abbrev Input (F : Type) := (Stock F × Cabinet F) × ℕ

def publish (x : Input F) := x.1.1.directory x.1.2 x.2
def root (x : Input F) := x.1.1.install x.1.2
def account (x : Input F) := ((x.2:ℝ)+1) * (root x).price

theorem fixed_root : Fixed F (root (F:=F)) := by
  have a := Fixed.var (F:=F) (X:=Input F)
  have r := a.fst.snd
  exact a.fst.fst.pair ((a.fst.fst.snd.snd.fst.inc (.num 1)).pair
    ((r.fst.fst.fst.fst.snd.fst).pair (r.fst.fst.fst.snd.pair r.snd)))

theorem pay_directory (f : I → Input F)
    (q : ∀ i j, j < (f i).2 → (WalkData.advance^[j] (root (f i))).Chargeable) :
    Paid F f (fun i => publish (f i)) (fun i => account (f i)) := by
  let T := fun i => account (f i)
  have h (i) := (root (f i)).price_size
  have nn (i) : 0 ≤ (root (f i)).price := by have := h i; linarith [Nat.cast_nonneg (α:=ℝ) (root (f i)).size]
  have l (i) : (root (f i)).price ≤ T i :=
    le_mul_of_one_le_left (nn i) (le_add_of_nonneg_left (by positivity))
  have b : Budget T := fun i => (le_add_of_nonneg_left
    (Nat.cast_nonneg (α:=ℝ) (root (f i)).size)).trans ((h i).trans (l i))
  have w := fixed_root.paid f b
  have r := w.seq (WalkData.pay_refs _ b (fun i =>
    (le_add_of_nonneg_right zero_le_one).trans ((h i).trans (l i))))
  have x := Fixed.var (F:=F) (X:=Input F)
  have g := ((w.pair (x.fst.fst.snd.snd.snd.snd.paid f b)).pair (x.snd.paid f b))
  refine r.pair (g.seq (WalkData.pay_build _ _ _ b ?_ q))
  intro i
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (nn i)

/-! One program builds the complete shared root archive with a bound expressed in the original dimensions and height cap. -/
def Valid (x : Input F) : Prop :=
  ∀ j, j < x.2 → (WalkData.advance^[j] (root x)).Chargeable

def cost (D n m : ℕ) : ℝ := ((D:ℝ)+1)*(((n:ℝ)+2)*((m:ℝ)+1))

end Stock

end NR53.Branched.Rescan.Period
