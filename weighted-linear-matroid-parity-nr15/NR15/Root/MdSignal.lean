import NR15.Root.MdFinish
import NR53.DunlinAtlasRebase
import NR53.LapwingColumnsRow

/-! Project either kind of reversal through a parent history. The incoming
functional may be a deferred vacuum row. Its value on 1 can vanish. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

def reads (M : Form F (Fin n → F)) (E : Op) : Test :=
  (scalarRow M).comp E.toLinearMap

theorem reads_eq (m : Spin A₀) (u : A₀ 1 = 1) (M : Form F (Fin n → F))
    (z : Ext F (Fin n → F)) : scalarRow (forestForm M A₀) z = vac (M.C (A₀ z)) :=
  (forestForm_vac M m u z).symm

structure Signal (c : Upper (Fin n)) (ρ φ : Fin n → Fin n) (π χ : Fin n → ℤ)
    (R T : Test) (Y W : List (Fin n)) (H : Form F (Fin n → F)) : Prop where
  separate : c.Separate
  pos : ∀ l β, c.Site l β → 0 < l
  nodup : (Y++W).Nodup
  outside : ∀ i ∈ W, i ∉ c.zone
  changes : c.Changed ρ φ Y
  residue : Upper.Residue c (twist (Y++W) π) (twist (Y++W) χ) H
  vacuum : ∀ z, R ((toggle F (Y++W)).symm z) ≠ 0 ↔ T (H.C z) ≠ 0

theorem signal_of_reverse {w b : ℤ} {x : Ext F (Fin n → F)}
    (a : Upper.Build r₀ c ρ π τ χ Q A₀)
    (r : Upper.Reversal c ρ φ π τ χ A₀ M w b x Y W p₂ Q' A₁ N H)
    (nz : vac (M.C (term F W.reverse * x)) ≠ 0) (outside : ∀ i ∈ W, i ∉ c.zone) :
    Signal c ρ φ π χ (scalarRow (forestForm M A₀)) (scalarRow (forestForm N A₁)) Y W H := by
  have d := r.display.clean.build
  refine ⟨a.separate,fun _ _ u => u.positive a,r.nodup,outside,r.changes,r.residue,?_⟩
  intro z
  rw [reads_eq a.operator a.confined.one,reads_eq d.operator d.confined.one,r.value]
  simp [nz]

theorem signal_of_release {w b : ℤ} {L : Set (Fin n)}
    (g : Spin A₀) (one : A₀ 1 = 1)
    (r : Restored c ρ φ L π χ τ w b M (G₀.trans A₀) Y p₂ K) :
    ∃ Q A₁ H N, Upper.Display true c φ (twist Y π) p₂ (twist Y χ) Q A₁ N ∧
      K = H.plus (forestForm N A₁) ∧
      Signal c ρ φ π χ (reads (forestForm M A₀) G₀)
        (scalarRow (forestForm N A₁)) Y [] H := by
  obtain ⟨Q,A₁,H,N,u,h,rfl⟩ := r.dictionary
  refine ⟨Q,A₁,H,N,u,rfl,u.clean.build.separate,fun _ _ v => v.positive u.clean.build,
    by simpa using r.nodup,by simp,r.pairs,by simpa using h,?_⟩
  intro z
  rw [List.append_nil,reads,LinearMap.comp_apply,reads_eq g one]
  have e := r.equation z
  rw [Form.combine] at e
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply] at e
  rw [LinearEquiv.coe_coe,e]
  have a := r.nonzero
  rw [LinearEquiv.trans_apply] at a
  change _ ↔ vac ((forestForm N A₁).C (H.C z)) ≠ 0
  simp [a]

def Commutes (S : Set (Fin n)) (E : Op) :=
  ∀ Y : List (Fin n), (∀ i ∈ Y, i ∉ S) → ∀ z, E ((toggle F Y).symm z) = (toggle F Y).symm (E z)

theorem Commutes.trans {E G : Op} {S U : Set (Fin n)} (a : Commutes S E) (b : Commutes U G)
    (h : S ⊆ U) : Commutes U (E.trans G) := by
  intro Y y z
  rw [LinearEquiv.trans_apply,a Y (fun i w k => y i w (h k)),b Y y,LinearEquiv.trans_apply]

theorem tracks_id (E : Op) : Crop.Tracks (Function.Embedding.refl _) E E :=
  fun z => by rw [Ledger.same_push,Ledger.same_push]

theorem commutes_chain (h : Synced (.refl _) B D c ρ π χ)
    (u : ∀ g, Confined (U g) (B.area g)) (l : List V) :
    Commutes c.hidden (Ledger.chain B U D l) :=
  fun _ off => Ledger.chain_out h u (tracks_id _) off

variable (u : ∀ g, Confined (U g) (B.area g)) (order : l₀.Nodup) (all : ∀ g, g ∈ l₀)
  (h : Synced (.refl _) B D c ρ π χ)
  (sig : Signal c ρ φ π χ R T Y W H)
  (s : X.Nodup) (v : ∀ i, i ∈ X ↔ i ∈ Y++W ∧ i ∉ c.hidden)

include u order all h sig s v in
theorem Signal.project (act : Change (.refl _) B D D' H Y) (d' : ∀ g, B.legal g (D' g))
    (z : Ext F (Fin n → F)) :
    R (Ledger.chain B U D l₀ ((toggle F X).symm z)) ≠ 0 ↔ T (Ledger.chain B U D' l₀ z) ≠ 0 := by
  obtain ⟨L,m,p,t⟩ := act.update_tracks h d' u order all (tracks_id _) sig.residue sig.separate
  obtain ⟨a,a₀,b⟩ := Ledger.split_inverse (F:=F) (Ledger.split_perm sig.nodup sig.outside s v m p)
  have e := sig.vacuum (toggle F L (Ledger.chain B U D l₀ z))
  rw [b,map_smul,smul_eq_mul] at e
  rw [commutes_chain h u l₀ X (fun i y => ((v i).mp y).2),Ledger.same_tracks t]
  simpa only [ne_eq,mul_eq_zero,not_or,not_false_eq_true,a₀,true_and,LinearEquiv.trans_apply,pairing_apply] using e

variable {r p : ℕ} {A : Mat F r p} {J V₀ : Selection p} {S S' : Selection r}
  {a : Layout p S n} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

include u order all h sig in
theorem Signal.advance
    (path : Lineage B D) (off : Commutes c.hidden E)
    (rep : Branched.Represents A J S a (R.comp (E.trans (Ledger.chain B U D l₀)).toLinearMap))
    (sub : S' ⊆ S) (vis : ∀ i, i ∈ a.used V₀ S' ↔ i ∈ Y++W ∧ i ∉ c.hidden) :
    ∃ D', Change (.refl _) B D D' H Y ∧ Lineage B D' ∧
      Synced (.refl _) B D' c φ (twist (Y++W) π) (twist (Y++W) χ) ∧
      Branched.Represents A (J ∆ V₀) S' (a.restrict sub)
        (T.comp (E.trans (Ledger.chain B U D' l₀)).toLinearMap) := by
  obtain ⟨b,w,k⟩ := h.turn sig.pos sig.changes sig.outside sig.residue.legal
  let D' := products (.refl _) B D b H
  have act : Change (.refl _) B D D' H Y := ⟨rfl,k⟩
  have y := path.updated h sig.pos sig.outside sig.residue.legal act
    (fun g => (w.valid g).held.current)
  refine ⟨D',act,y,w,rep.rotate sub (a.fresh V₀ S') rfl ?_⟩
  intro z
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.trans_apply]
  rw [off _ (fun i m => ((vis i).mp m).2)]
  exact Signal.project u order all h sig (a.fresh V₀ S') vis act w.valid _

end NR53.Wedge.Spin.Deferred.Nested
