import NR53.InitLabPeriodLaunchpad
import NR53.InitLabPeriodLeafOrigin
import NR53.PrefixRefill
import NR53.TieLabObserveEntry

/-! The current pin of a contracted leaf remains inside its mask, and its fibre cannot contain an exposed axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool} {u z : Fin n → Pile F}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
namespace Bound

theorem fibre_hidden (w : Upper.Kept (tag x n).Known a o X ρ π p s P B)
    (labs : Refill.Labels root ρ X) (h : i ∈ X.hidden) :
    root i ∈ X.hidden ∧ root (root i) = root i ∧ ∀ j, root j = root i → j ∈ X.hidden := by
  induction w with
  | real => exact h.elim
  | cut _ pin names =>
    have r := (labs i h).1.trans (names _ h)
    have z := (labs i h).2 (root i)
    exact ⟨r.symm ▸ pin,z.mp (r.symm ▸ pin),fun j => ((labs i h).2 j).mpr⟩
  | merge _ _ _ g k =>
    rcases h with b|b
    · obtain ⟨u,r,v⟩ := g labs.1 b
      exact ⟨.inl u,r,fun j y => .inl (v _ y)⟩
    obtain ⟨u,r,v⟩ := k labs.2 b
    exact ⟨.inr u,r,fun j y => .inr (v _ y)⟩
  | raise _ _ _ _ _ _ _ _ _ _ _ g => exact g labs h
  | adjust _ _ e g => exact g (labs.congr (fun i t => (e i t).2.2.2.symm)) h

theorem Launchpad.marking (w : Launchpad x τ b real root mask v X)
    (q : Face x root X E p P B)
    (fixed : ∀ i, root (root i) = root i)
    (times : ∀ i ∈ X.hidden, len i.val = len (root i).val)
    (bound : ∀ i ∈ X.hidden, 0 < len i.val) : Marking x n mask len := by
  refine ⟨?_,?_,fun i y => bound i ((w.marks i).mp y)⟩
  · intro i
    rw [w.current,Bool.eq_iff_iff,w.marks,w.marks]
    constructor
    · exact fun h => (fibre_hidden q.tape.kept w.labels h).1
    intro h
    obtain ⟨_,_,k⟩ := fibre_hidden q.tape.kept w.labels h
    exact k i (fixed i).symm
  intro i h
  rw [w.current]
  exact times i ((w.marks i).mp h)

/-! The outer file determines the visible prices. Unchanged two-axis gates can have a separate owner outside this region. -/
section

def renewPiles (n : ℕ) (x : Refill.File F) (mask : Mem Bool) (len : Mem ℕ) :=
  tab (blankPile F) n (fun i => anchor mask x.root len i (x.towers i))

def deposited (n : ℕ) (x : Refill.File F) (mask : Mem Bool) (len : Mem ℕ)
    (y : Cabinet F) : Cabinet F :=
  (y.1,renewPiles n x mask len)

theorem deposited_piles (w : x.width = n) :
    piles n (deposited n x mask len y) = shows x n mask len := by
  funext i
  rw [piles,deposited]
  dsimp only
  rw [renewPiles,tab_in _ _ i.isLt,File.towers,tab_in _ _ (i.isLt.trans_eq w.symm),
    File.line,tab_in _ _ (i.isLt.trans_eq w.symm)]
  rfl

structure Surround (y : Cabinet F) (x : Refill.File F) (X : Upper (Fin n))
    (f : Fin n → Fin n) (p : Fin n → ℤ) : Prop where
  rows : y.1.1.1.1.1.2 = x.rows
  keys : ∀ i ∈ X.zone, currentPin n y i = f i
  prices : ∀ i ∈ X.zone, y.1.1.1.2 i.val = p i
  split : ∀ i ∉ X.zone, currentPin n y i ∉ X.zone
  idempotent : ∀ i ∉ X.zone, currentPin n y (currentPin n y i) = currentPin n y i
  binary : ∀ i ∉ X.zone, TwoAxes {k | currentPin n y k = currentPin n y i}

namespace Surround

variable (a₀ : Surround y x X f p)
include a₀

theorem colour :
    Front.paint n (deposited n x mask len y).1.1 = tones n x.rows := by
  funext i
  change (if Hubs.side (small n y.1.1.1.1.1.2) i then (1:ℤ) else -1) = _
  rw [a₀.rows,Restitch.paint_eq]
  rfl

theorem side :
    Stock.columns n (deposited n x mask len y) = Hubs.side (small n x.rows) := by
  change Hubs.side (small n y.1.1.1.1.1.2) = _
  rw [a₀.rows]

theorem part (d : Division X.full f) (e : i ∈ X.zone) :
    {k | currentPin n y k = currentPin n y i} = Reader.part f (f i) := by
  ext k
  constructor
  · intro t
    change currentPin n y k = currentPin n y i at t
    rw [a₀.keys _ e] at t
    have u : k ∈ X.zone := by_contra (fun b =>
      a₀.split _ b (t.symm ▸ (d.inside _ e).1))
    exact (a₀.keys k u).symm.trans t
  intro t
  exact (a₀.keys k (d.closed (d.inside _ e) t)).trans (t.trans (a₀.keys _ e).symm)

end Surround

end

/-! Use the same numerical labels on the exposed region after inserting the marker. -/
theorem Surround.off (a₀ : Surround y x X f p) (d : Division X.full f)
    (e : i ∉ X.zone) (g : currentPin n y j = currentPin n y i) :
    j ∉ X.zone := fun u => a₀.split i e (g ▸ ((a₀.keys _ u).symm ▸ (d.inside _ u).1))

theorem Surround.fees (a₀ : Surround y x X f p)
    (t₀ : Tops x E root (origins x n) p x.count X.full B P f G)
    (w : x.width = n) (i : Fin n) (h : i ∈ X.zone) (e : mask i.val ≠ true) :
    leafPrice n (deposited n x mask len y) i = x.table.2 i.val := by
  rw [leafPrice,startPrices,deposited_piles w]
  change originalPrice i (currentPin n y i) (y.1.1.1.2 i.val) _ = _
  rw [a₀.keys _ h,a₀.prices _ h,shows,adjusted,anchor,ite_eq_right e]
  exact (t₀.past h).2.symm

theorem unstored
    (w : Upper.Kept (tag x n).Known a 0 X ρ π p s P B)
    (count : x.count = X.nodes) (e : i ∉ X.zone) :
    x.pile n x.count i = blankPile F := by
  have y : 0+X.nodes = x.count := (zero_add _).trans count.symm
  have z := w.taped.span
  rw [y] at z
  rw [File.pile,Refill.after z (Nat.zero_le _) e]
  rfl

end Bound

end NR53.Branched.Rescan.Period
