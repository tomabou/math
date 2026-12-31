import NR53.TieLabTrigger
import NR53.RestitchForest
import NR53.RestitchFinal
import NR53.ResetPriority
import NR53.UncutScans

/-! Ordering the complete local pair set. The enumeration of pairs in the proof is irrelevant to the ranking of the actual axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K C D G J R : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
open Wedge.Spin Phys.Reader
variable {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {r : Bool} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}

open Branched Branched.Refill
variable {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {a : ℕ} {labels : Mem ℕ} {fees : Mem ℤ} {bks : Mem (Grid F)}
  {y : Refill.File F} {γ : Spin.Structure (Fin n)}
  {g : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
variable {Y : Type} {q : Fin n → Y} {L : ℕ} {c : Mem F}
open Front.Look Branched.Restitch
variable {base : Mem ℕ}

def localTip (τ : Reprice.Task X n) (k : ℕ) :=
  if e : k < Fintype.card X then (τ.fst ((Fintype.equivFin X).symm ⟨k,e⟩)).val else 0

theorem localTip_at (τ : Reprice.Task X n) (k : Fin (Fintype.card X)) :
    localTip τ k.val = (τ.fst ((Fintype.equivFin X).symm k)).val := by
  simp [localTip,k.isLt]

theorem localSetup (size : y.width = n) (rows : y.rows ≤ n)
    (lab : ∀ i, y.root i.val = (Recording.label τ i).val) (num : Numbered y n base) :
    Restitch.Setup y (Fintype.card X) (localTip τ) (Recording.label τ) := by
  have m := Fintype.card_congr τ.place
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at m
  refine ⟨size,rows,by omega,by omega,lab,Reader.binary τ,?_,?_,?_,num.priority⟩
  · intro i;simp [Recording.label]
  · intro i h
    change τ.snd (τ.name i) = i at h
    exact ⟨τ.fst (τ.name i),by simp [Recording.label,h],fun z => τ.diff _ (z.trans h.symm)⟩
  intro i j t
  dsimp only at t
  rw [localTip_at,localTip_at,lab,lab] at t
  simp only [Recording.label,Reprice.Task.left] at t
  exact (Fintype.equivFin X).symm.injective (congrArg Prod.fst (τ.place.injective (Fin.ext t)))

theorem localTag (h : γ.Pairs (PairId τ)) :
    γ.Pairs (Restitch.leafTag (fun _ _ => True) (Recording.label τ) (localTip τ)
      (p:=Fintype.card X)) := by
  induction γ with
  | void => trivial
  | pair j i =>
    obtain ⟨k,rfl,rfl⟩ := (show PairId τ j i from h)
    exact ⟨by simp [Recording.label],by simp [Recording.label],(Fintype.equivFin X) k,
      by rw [localTip_at,Equiv.symm_apply_apply],trivial⟩
  | merge _ _ u v => exact ⟨u h.1,v h.2⟩
  | stretchBy _ _ u => exact u h

theorem numbered_blocks {bks' : Mem (Grid F)}
    (v : Numbered (page n a labels fees κ bks) n base) :
    Numbered (page n a labels fees κ bks') n base := by
  obtain ⟨ρ,u,g⟩ := v.chosen
  exact ⟨v.num,ρ,Restart.keep_ordering
    (y:=(page n a labels fees κ bks,default,fun _ => 0)) u bks',g⟩

end NR53.Repair.Actual
