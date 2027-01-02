import NR15.Tier.SrFoot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}
variable {K L G : Matrix (Fin n) (Fin n) F} {price delay : Fin n → ℤ}
  {α t : ℤ} {color : Fin n → Bool} {W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {s : Bundle F} {probe : ℕ → Fin n → F}
open NR53.Wedge.Spin NR53.Phys.Reader NR53.Branched NR53.Branched.Refill
variable {V X Y : Type} [Fintype V] [Fintype X] {pivot : Fin n}
  {times : V → ℤ} {arm : V → Fin n → F} {τ : Reprice.Task X n}
  {q r₀ : Fin n → Y} {π p : Fin n → ℤ} {κ : Replace.Packet F}
  {β : Spin.Structure (Fin n)} {labels : Mem ℕ} {fees : Mem ℤ}
variable {Q : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)} {g₀ : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
  {file : Refill.File F} {budget : ℕ}
variable {b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z}
  {N : (Fin n → F) →ₗ[F] (Fin n → F)}
open Archive

def Ground (n : ℕ) (labels : Mem ℕ) (z : Cabinet F) :=
  ∀ i : Fin n, foot (pins z i.val) (z.2 i.val) = labels i.val

theorem cell_ground (y : Refill.File F) (i j : ℕ) :
    foot (y.cell i j).1 (y.cell i j).2.2 = y.root i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change foot (y.write i j (y.cell i j)).1 (y.write i j (y.cell i j)).2.2 = _
    rw [Refill.File.write]
    split
    · dsimp only
      rw [foot_add]
      exact ih
    exact ih

theorem local_ground (y : Refill.File F) (u : Mem F) (α : ℤ) (b : ℕ) :
    Ground y.width y.root (localInput y u α b) := by
  intro i
  change foot (y.heads i.val) (y.towers i.val) = _
  simp only [Refill.File.heads,Refill.File.towers,Refill.File.line,tab_in _ _ i.isLt]
  exact cell_ground _ _ _

theorem stay_ground (t : ∀ i, TrueDepth (piles n z i)) (j : Walk R z P y)
    (h : Ground n labels z) : Ground n labels y := by
  induction j with
  | stop => exact h
  | step w _ ih =>
    apply ih (StepView.next_depth w t)
    intro i
    exact (foot_hop (t i) (i.isLt.trans_eq w.state.root.data.length.symm)).trans (h i)

theorem Started.ground
    (b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z) :
    Ground n labels (conclude z) := by
  obtain ⟨_,_,_,_,_,_,_,_,r,_⟩ := b.ready
  apply stay_ground b.init.depth (Front.walk r.ready)
  change Ground n labels (thin z)
  rw [b.run.input]
  exact local_ground (emptyPage n a labels fees κ) u (price pivot) budget

theorem Started.sum
    (b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z) :
    ∀ i : Fin n, Pile.Sums i.val (piles n (conclude z) i) := by
  obtain ⟨_,_,_,_,_,_,_,_,r,_⟩ := b.ready
  apply (Front.walk r.ready).sums
  change ∀ i : Fin n, Pile.Sums i.val (piles n (thin z) i)
  rw [b.run.input]
  exact fun i => Refill.sums_towers (emptyPage n a labels fees κ) i.isLt

end NR15.Small.Screen

