import NR53.RestitchMarks
import NR53.BandsWalk
import NR53.BandsBound

/-! Postorder invariant for the directory. It records the names of actual leaves and their return labels, independently of all empty or discarded groups. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Recover Phys.Reader
open scoped Classical
variable {a : Fin n → Fin p → Prop} {root f g : Fin n → Fin n} {k : Fin n}
  {π q s t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F} {X : Set (Fin n)}
  {α β : Spin.Structure (Fin n)} {P₀ P₁ : FamilyOut F (Fin n)}
  {A : Form F (Fin n → F)}
  {B B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : Tagged F (Fin n) (Fin p)} {Q R : Fin n → Tagged F (Fin n) (Fin p)} {b : Bool}

abbrev book (x : Refill.File F) (p : ℕ) (tip : Mem ℕ) (n o : ℕ) :=
  IndexStack.memory (p:=p) (run x p tip o).2 (small n x.rows) (tones n x.rows)

def leafTag (a : Fin n → Fin p → Prop) (root : Fin n → Fin n) (tip : Mem ℕ)
    (j i : Fin n) :=
  root j = j ∧ root i = j ∧ ∃ k : Fin p, tip k.val = i.val ∧ a j k

structure Setup (x : Refill.File F) (p : ℕ) (tip : Mem ℕ) (root : Fin n → Fin n) : Prop where
  width : x.width = n
  rows : x.rows ≤ n
  limit : n ≤ 4*(massOf (small n x.rows)+p+1)
  count : p ≤ n
  label : ∀ i : Fin n, x.root i.val = (root i).val
  binary : Binary root
  fixed : ∀ i, root (root i) = root i
  mate : ∀ i, root i = i → ∃ k, root k = i ∧ k ≠ i
  inj : Function.Injective (fun k : Fin p => x.root (tip k.val))
  priority : Priority x n

def saturated (root : Fin n → Fin n) (X : Set (Fin n)) :=
  ∀ i ∈ X, ∀ j, root j = root i → j ∈ X

structure Line (x : Refill.File F) (a : Fin n → Fin p → Prop) (tip : Mem ℕ)
    (o : ℕ) (q : Fin n → ℤ) (j : Fin n) (X : Set (Fin n))
    (Y : Tagged F (Fin n) (Fin p)) : Prop where
  live : ∀ i ∈ X, Live x n o i j (q i)
  flag : ∀ i ∈ X, favored x n i o ↔ i = j ∧ IndexStack.wide i X
  mass : ∀ i ∈ X, extent x n i o = X.ncard
  safe : Certified x o X j q
  bands : Bands.Tree (rowBits n x.rows) (x.pile n o) X j
  badge : Badge a (book x p tip n o) (tones n x.rows) q (x.pile n o) j X Y

theorem Line.thin (e : Line x a tip o q j X Y) : Phys.binary (rowBits n x.rows) X :=
  e.bands.thin.small

def unnamed (Q : Fin n → Tagged F (Fin n) (Fin p)) := fun k => forget (Q k)

structure Station (x : Refill.File F) (a : Fin n → Fin p → Prop) (tip : Mem ℕ)
    (root : Fin n → Fin n) (o : ℕ) (α : Spin.Structure (Fin n))
    (q : Fin n → ℤ) (P₀ : FamilyOut F (Fin n)) (f : Fin n → Fin n)
    (Q : Fin n → Tagged F (Fin n) (Fin p)) : Prop where
  split : Division α f
  closed : saturated root α.zone
  central : Central (unnamed Q)
  raw : Spin.Parallel P₀ (Join (unnamed Q) (centers f α.zone))
  part : ∀ k ∈ centers f α.zone, Line x a tip o q k (Reader.part f k) (Q k)

theorem Line.change (d : Setup x p tip root) (e : Line x a tip o q j X Y)
    (l : o ≤ m) (y : ∀ i ∈ X, t i = q i)
    (g : ∀ i ∈ X, x.cell i.val m = x.cell i.val o)
    (u : ∀ i ∈ X, ∀ k, o ≤ k → k < m → ¬Selected x n k i) :
    Line x a tip m t j X Y := by
  refine ⟨?_,fun i h => (unchanged l (u i h)).trans (e.flag _ h),
    fun i h => (extent_away l (u i h)).trans (e.mass _ h),e.safe.change l y g u,?_,
    move d.width l (odd _ _) e.badge y g⟩
  · intro i h
    obtain ⟨a,b⟩ := e.live i h
    exact ⟨by rw [g _ h,a],by rw [y _ h,← b,File.price,File.price,g _ h]⟩
  apply e.bands.change
  exact fun i h => Or.inl (by rw [File.pile,File.pile,g _ h])

theorem Station.live (e : Station x a tip root o α q P₀ f Q) (h : i ∈ α.zone) :
    Live x n o i (f i) (q i) :=
  (e.part _ (e.split.inside _ h)).live _ rfl

theorem Station.change (d : Setup x p tip root) (e : Station x a tip root o α q P₀ f Q)
    (m : ∀ i ∈ α.zone, q i = t i) :
    Station x a tip root o α t P₀ f Q :=
  ⟨e.split,e.closed,e.central,e.raw,fun _ h =>
    (e.part _ h).change d le_rfl (fun _ v => (m _ (e.split.closed h v)).symm)
      (fun _ _ => rfl) (by intro _ _ _ _ _;omega)⟩

end NR53.Branched.Restitch
