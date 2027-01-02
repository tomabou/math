import NR53.RestitchForest
import NR53.RestartReady

/-! The surviving singleton pairs inject into the marked axes. Original input IDs give the distinct addresses for the real leaves. -/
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
  {i j k : Fin n} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}

open Packing
variable {y : Package F}
namespace Supports
variable (a : Supports A w L J S l τ y α q P₀ A₀ H)
include a

theorem sizes :
    n ≤ 4*(massOf (small n y.1.rows)+p+1) ∧ p ≤ n := by
  have m := Fintype.card_congr τ.place
  simp only [Ordinary.Name,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_bool,Fintype.card_coe] at m
  let e := fun i : ↥S => (⟨(Units τ i).val,a.light i⟩ : Fin y.1.rows)
  have g : Function.Injective e :=
    fun _ _ t => unit_inj τ (Fin.ext (congrArg (@Fin.val y.1.rows) t))
  have r := Fintype.card_le_of_injective e g
  rw [Fintype.card_coe,Fintype.card_fin] at r
  rw [massOf,small_card a.small]
  omega

theorem setup (priority : Restitch.Priority y.1 n) :
    Restitch.Setup y.1 p y.2.1.1 (Recording.label τ) := by
  refine ⟨a.size,a.small,a.sizes.1,a.sizes.2,a.label,Reader.binary τ,?_,?_,?_,priority⟩
  · intro i
    simp [Recording.label]
  · intro i h
    change τ.snd (τ.name i) = i at h
    exact ⟨τ.fst (τ.name i),by simp [Recording.label,h],fun z => τ.diff _ (z.trans h.symm)⟩
  have u (i : Fin p) : y.1.root (y.2.1.1 i.val) = (τ.snd (.inl i)).val := by
    rw [a.listed.tip,a.label]
    change (Recording.label τ (τ.fst (.inl i))).val = _
    simp [Recording.label]
  intro i j t
  dsimp only at t
  rw [u,u] at t
  exact Sum.inl.inj (congrArg Prod.fst (τ.place.injective (Fin.ext t)))

omit a in
theorem names (h : Names (layout τ) v) (m : α.Pairs (realPair τ)) :
    α.Pairs (Restitch.leafTag (ticket τ) (Recording.label τ) v.1) := by
  induction α with
  | void => trivial
  | pair j i =>
    obtain ⟨k,rfl,rfl⟩ := m
    exact ⟨by simp [Recording.label],by simp [Recording.label],k,h.tip k,
      by simp [ticket,Drain.identified,Ordinary.realId]⟩
  | merge _ _ c d => exact ⟨c m.1,d m.2⟩
  | stretchBy _ _ c => exact c m

theorem station (priority : Restitch.Priority y.1 n) :
    ∃ f Q, Restitch.Station y.1 (ticket τ) y.2.1.1 (Recording.label τ) y.1.count α q P₀ f Q :=
  Restitch.complete (a.setup priority) a.order (names a.listed a.pairs) (fun _ _ => rfl) a.count

end Supports

end NR53.Branched.Restart
