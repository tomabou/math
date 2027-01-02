import NR53.InitLabPeriodRenewLive
import NR53.BranchedMove

/-! Restore the precise search argument from a reset cabinet sharing the original matrix. Address, rank, and clock constraints are inherited from the previous launch. -/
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
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
open Restart
variable {Ω : Form F (Fin n → F)} {i₂ : Fin n} {u₀ : Mem F} {i₀ : ↥S}
namespace Bound
variable {a₁ : Ordinary.Answer} {opt : ℕ × ℕ × Bool}
   {τ₁ : Reprice.Task (Ordinary.Name m (chosen r a₁.2)) n}
variable {U V : Type} [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ V}
    {pieces : V → FamilyOut F (Fin n)}
    {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {e₀ : ↥(chosen r a₁.2) → Fin n}
    {t₁ : Palette n m} {val₀ : Mem ℕ} {Y₁ : Tableau F}
variable {z₀ : Depot F} {stepCount : ℕ} {ρ₀ : Fin n → ℕ}
    {k₁ : Fin n} {h₁ h₂ g₁ g₂ : Pile F} {π₁ π₂ : ℤ} {a₂ : Bool}
    {u g : Fin n → Pile F} {v₁ : Fin n → Fin n → F}
    {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}

section
variable {rank t' : ℕ} {y' : Cabinet F}
  {U' V' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' V'}
  {pieces' : V' → FamilyOut F (Fin n)}

set_option maxHeartbeats 950000 in
theorem Live.restore
    (v : Live (a₁:=a₁) τ₁ y c b root Y₁ opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (q : Settled R' y' pieces' g₀ q₀)
    (w : WindowBounds n m rank d D t' N opt)
    (st : Stationed c b (ticket τ₁) D d H t' N ρ₀ y₀ y')
    (re : Resilient n c H y')
    (board : OnBoard E root y') (enc : Flip.Encodes Y₁.1 E (Stock.columns n y))
    (row : y'.1.1.1.1.1.2 = y.1.1.1.1.1.2)
    (sides : Stock.columns n y' = Stock.columns n y)
    (paint : Front.paint n y'.1.1 = Front.paint n y.1.1) :
    Live (a₁:=a₁) τ₁ y' c b root Y₁ opt rank H N d D t' ρ₀ y₀ R' g₀ q₀ e₀ := by
  have old := v.stage.request
  have scope : Stock.scope R' (others R' g₀) = Stock.scope R (others R g₀) := by
    refine (released_scope q.aux.head q.aux.single).trans ?_
    exact (released_scope (R:=startHubs R y.1.1) old.display.head old.display.single).symm
  have vis : Mark.Exposed (layout τ₁) root (Stock.scope R' (others R' g₀)) c :=
    scope.symm ▸ v.visible
  have out : ∀ i ∉ Stock.scope R' (others R' g₀), c.virtual i.val ≠ true :=
    scope.symm ▸ v.stage.image.outside
  have req : Stock.Entrance (startHubs R' y'.1.1) y' g₀ q₀ r a₁ e₀ b.2.2 opt := by
    have z : (litData y'.1.1).1.2 = (litData y.1.1).1.2 := row
    exact ⟨q.graph,q.thin st.order,q.tips,old.gates,old.cover,
      fun i => (old.sides i).trans_eq z.symm,old.saved,old.pos,z.symm ▸ old.cap⟩
  have rows : y'.1.1.1.1.1.2 ≤ rank := row.le.trans v.rows
  obtain ⟨shape,span₀,z⟩ := v.stage.image.casting
  rw [← paint] at z
  have trace := board.frame (Y₁:=Y₁) q z v.keys out (sides.symm ▸ enc)
    v.stage.display.size st.sums
  exact ⟨w,rows,st,re,(w.launch st trace v.keys vis req rows).1,
    vis,(board.view q.stack.root.data).2,v.keys⟩

end

/-! Isolated tips are outside the ordinary join. Rearming them preserves the scalar tests word by word, including the empty word. -/
section
variable {rank : ℕ} {U' V' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' V'}
  {pieces' : V' → FamilyOut F (Fin n)}

theorem reset_mirror (R : Hubs D₀ V) (pieces : V → FamilyOut F (Fin n))
    (y : Cabinet F) (g : Fin n → Prop) (q : Fin n → Fin n) :
    Wedge.Mirror (protectedAxes g q) (Join pieces (others R g))
      (Join (resetParts R pieces g y) (others R g))
      (matrixForm D₀.form) (matrixForm D₀.form) := by
  have eq (i) (v : i ∈ others R g) : pieces i = resetParts R pieces g y i :=
    (ite_eq_right v).symm
  exact ⟨fun w => exists_congr (fun x => renew_join eq w x),
    fun _ _ w => exists_congr (fun x => and_congr_left fun _ => renew_join eq w x)⟩

structure Motion (z₀ : Depot F) (root : Fin n → Fin n)
    {U V : Type} [Fintype U] {D₀ : Family F (Fin n) U} (R : Hubs D₀ V)
    (pieces : V → FamilyOut F (Fin n)) (g₀ : Fin n → Prop) (q₀ : Fin n → Fin n)
    {U' V' : Type} [Fintype U'] {D' : Family F (Fin n) U'} (R' : Hubs D' V')
    (pieces' : V' → FamilyOut F (Fin n)) : Prop where
  raw : Portals R' (run z₀ 1) pieces' g₀ q₀
  settled : Settled R' (Branched.start (moved z₀ 1) 0)
    (resetParts R' pieces' g₀ (run z₀ 1)) g₀ q₀
  rigid : Rigid R R' (protectedAxes g₀ q₀)
  mirror : Wedge.Mirror (protectedAxes g₀ q₀) (Join pieces (others R g₀))
    (Join (resetParts R' pieces' g₀ (run z₀ 1)) (others R' g₀))
    (matrixForm D₀.form) (matrixForm D'.form)
  fees : ∀ i, g₀ i → Front.fees R' pieces' (axis F i) = Front.fees R pieces (axis F i)
  singles : ∀ i, g₀ i → (moved z₀ 1).1.1.2 (q₀ i).val = z₀.1.1.2 (q₀ i).val - 2
  carry : ∀ E f, Phys.View E root (piles n (Branched.start z₀ 0)) (Wedge.home R) D₀.B f →
    OnBoard E root (Branched.start (moved z₀ 1) 0)

end

end Bound

end NR53.Branched.Rescan.Period
