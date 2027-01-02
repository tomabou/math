import NR53.InitLabPeriodRenewTree
import NR53.InitLabPeriodMotionFee
import NR53.InitLabPeriodShift

/-! Each pair of columns in the same physical leaf reads identical lengths at every shared depth, including the bottom virtual duration. -/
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
variable {rank : ℕ} {U' V' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' V'}
  {pieces' : V' → FamilyOut F (Fin n)}

theorem length_at_same (h : Pile.Same h₁ h₂) (v : d ≤ h₁.2.1) :
    lengthAt h₁ d = lengthAt h₂ d := by
  by_cases e : d = 0
  · subst d
    exact h.len
  rw [lengthAt,lengthAt,ite_eq_right e,ite_eq_right e,← h.height,h.cells _ (by omega)]

theorem paired_length (q : Shelf s p u j L P)
    (v : Phys.Tree E root u j L v₁)
    (a : TrueDepth (u i)) (b : TrueDepth (u k₁))
    (l : i ∈ L) (eq : root i = root k₁) (x : d ≤ (u i).2.1) :
    lengthAt (u i) d = lengthAt (u k₁) d := by
  induction q generalizing v₁ d with
  | flat _ _ empty _ =>
    have z := a.head.mp (empty i l)
    have e := empty k₁ (v.closed i l k₁ eq)
    have r : d = 0 := by omega
    subst d
    exact (empty i l).trans e.symm
  | @high p u j L P B t _ _ _ len _ points info kids _ _ ih =>
    have l' := v.closed i l k₁ eq
    cases d with
    | zero => exact (len _ l).trans (len _ l').symm
    | succ d =>
      obtain ⟨r,h⟩ := v.opened points info
      have ch := info.child _ l
      have hk := points.from_old _ l'
      have hi := points.from_old _ l
      have a₀ := paired_old a (points.exists_at _ l) hi
      have b₀ := paired_old b (points.exists_at _ l') hk
      have r₀ := (paired_tree (kids _ ch) (h.trees _ ch) a₀ b₀ rfl eq).height
      have le : d ≤ (B.old i).2.1 := by rw [hi.height];change d ≤ (u i).2.1-1;omega
      rw [← level_pop,← level_pop,← length_at_same hi le,
        ← length_at_same hk (le.trans_eq r₀)]
      exact ih _ ch (h.trees _ ch) a₀ b₀ rfl le

/-! The virtual lengths consumed by a reversal are read from the current cabinet, and they are positive and constant on the whole leaf. -/
theorem Live.common_length
    (v : Live (a₁:=a₁) τ₁ y c b root Y₁ opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (eq : root i = root k₁) :
    currentLengths n y i.val = currentLengths n y k₁.val := by
  obtain ⟨parts,w⟩ := v.stage.image.branches
  obtain ⟨C,f,h,_⟩ := v.stage.image.matrix
  have a := v.stage.display.depth_valid
  have z := h.here i
  have e : {l | Wedge.home R l = Wedge.home R i} = {l | R.ofAxis l = R.ofAxis i} :=
    Set.ext (fun l => home_iff R l i)
  rw [e] at z
  have r := (paired_view w h a eq).height
  rw [currentLengths,tab_in _ _ i.isLt,tab_in _ _ k₁.isLt]
  change lengthAt (piles n y i) ((piles n y i).2.1-1) =
    lengthAt (piles n y k₁) ((piles n y k₁).2.1-1)
  rw [← r]
  exact paired_length (w.saved (R.ofAxis i)) z (a _) (a _) rfl eq (Nat.sub_le ..)

theorem Live.lengths
    (v : Live (a₁:=a₁) τ₁ y c b root Y₁ opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (i : Fin n) (h : c.virtual i.val = true) :
    currentLengths n y i.val = currentLengths n y (root i).val ∧
      0 < currentLengths n y i.val := by
  refine ⟨v.common_length (v.stage.image.fixed i).symm,?_⟩
  rw [read_lengths _ c _ i h]
  have e : 0 < c.levels n i := Nat.zero_lt_one.trans_eq (cutoff v.station h).symm
  exact length_pos (v.station.clock.depth i)
    (Nat.sub_lt (e.trans_le (v.station.clock.time i).held) (by decide))

end Bound

end NR53.Branched.Rescan.Period
