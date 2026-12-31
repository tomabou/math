import NR53.LapwingRestoreMask
import NR53.PrintSource
import NR53.DunlinAtlasDictionary
import NR53.LapwingShelfDelivered
import NR53.RestartAligned

/-! Read the common colour of both legs from a filled structure regardless of leaf orientation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open NR53.Branched NR53.Branched.UpperFile NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Crop
variable {V : Type} [Fintype V] {n k : ℕ} {B : Base V n} {D : V → Act F n}
  {v : Log F} {e : Fin x.width ↪ Fin n}
  
open Phys Refill Rescan.Period Recovery.Extract
open scoped Classical symmDiff
variable [DecidableEq V] {m d h : ℕ} {S U : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {sub : U ⊆ S} {z : Restart.Labels} {root' : Fin x.width → Fin x.width}
  {M : Mem (Pile F)} {D₀ : ℕ} {len : Mem ℕ}
  {o : Atlas F V n d m} {K : Mat F d m} {costs : Fin m → ℤ} {L : Prices d h}
  {J J₀ : Selection m}
  {g : Fin (z.width x.bitAt) ↪ Fin x.width}
  {τ' : Reprice.Task (Ordinary.Name m U) (z.width x.bitAt)}
  {φ : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {a : Upper (Fin (z.width x.bitAt))} {Q : FamilyOut F (Fin (z.width x.bitAt))}
  {G : Ext F (Fin (z.width x.bitAt) → F) ≃ₗ[F] Ext F (Fin (z.width x.bitAt) → F)}
  {f : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {T : Fin (z.width x.bitAt) → FamilyOut F (Fin (z.width x.bitAt))}
open NR53.Branched.Rescan.Period.Bound Substitute.Pool Ordinary
variable {answer : Answer} {opt : ℕ × ℕ × Bool} {rank maxH width span tick N : ℕ}
  {head : Mem ℕ} {b₀ : Addr} {lit : Mem Bool}
variable {y₁ : Reentry F}
open Phys.Reader Phys.Reader.Collect Phys.Bands.Level Packing Recovery NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Cabinet F} {r₁ η c₁ : ℕ} {stack : IndexStack F}
  {addr : Addr} {board₀ : Flip.Board F} {C₁ : Matrix (Fin n) (Fin n) F}
  {D₁ H₁ : ℕ} {s₀ : Fin n → ℤ} {R₁ : Region} {ν : V → R₁.H} {d₀ : V → ℕ}
  {e₁ : Fin y₁.width ↪ Fin n} {X : Upper (Fin y₁.width)}
  {φ₁ : Fin y₁.width → Fin y₁.width} {q₁ : Fin y₁.width → ℤ}
  {σ₁ : Reprice.Task (Ordinary.Name m (chosen d answer.2)) y₁.width}
  {P₂ : FamilyOut F (Fin y₁.width)}
  {G₁ : Ext F (Fin y₁.width → F) ≃ₗ[F] Ext F (Fin y₁.width → F)}
  {C₂ : Form F (Fin y₁.width → F)} {δ : ℝ} {solver : Code F (Blocks.Task F) IDs}
open Circuit Elim
variable {d₂ : Desk F} {out : Returned F}
  {t₁ : Fin y₁.width → Bool} {p₁ : Fin y₁.width → ℤ}
variable {changes : Selection m} {Z₁ : List (Fin y₁.width)} {old bits : Mem Bool}

theorem labeled_side {β : Spin.Structure (Fin y₁.width)}
    (a : β.Pairs (Restart.eitherWay σ₁)) (b : β.uniform p₁) (i : Fin m)
    (on : (Branched.layout σ₁).leg (i,false) ∈ β.zone) :
    p₁ ((Branched.layout σ₁).leg (i,false)) = p₁ ((Branched.layout σ₁).leg (i,true)) := by
  induction β with
  | void => exact False.elim on
  | pair j k =>
    rcases (show Restart.eitherWay σ₁ j k from a) with ⟨u,rfl,rfl⟩|⟨u,rfl,rfl⟩
    · change (Branched.layout σ₁).leg (i,false) = (Branched.layout σ₁).leg (u,true) ∨
        (Branched.layout σ₁).leg (i,false) = (Branched.layout σ₁).leg (u,false) at on
      rcases on with h|h
      · exact False.elim (Bool.false_ne_true (congrArg Prod.snd ((Branched.layout σ₁).pair h)))
      have e : i = u := congrArg Prod.fst ((Branched.layout σ₁).pair h)
      subst u
      exact Eq.symm b
    · change (Branched.layout σ₁).leg (i,false) = (Branched.layout σ₁).leg (u,false) ∨
        (Branched.layout σ₁).leg (i,false) = (Branched.layout σ₁).leg (u,true) at on
      rcases on with h|h
      · have e : i = u := congrArg Prod.fst ((Branched.layout σ₁).pair h)
        subst u
        exact b
      exact False.elim (Bool.false_ne_true (congrArg Prod.snd ((Branched.layout σ₁).pair h)))
  | merge _ _ f g => exact Or.elim on (f a.1 b.1) (g a.2 b.2)
  | stretchBy _ _ f => exact f a b on

theorem same_lower {β : Spin.Structure (Fin y₁.width)}
    (a : β.Pairs (Restart.eitherWay σ₁)) (b : β.uniform p₁) (z : β.zone = Restart.realm σ₁) :
    Twin (Branched.layout σ₁) p₁ := by
  intro i
  apply labeled_side a b
  rw [z]
  exact ⟨(i,false),rfl⟩

/-! The lower restoration exposes the final full-width basis and preserves the value and all visible choices. -/
def renewToll (σ : Reprice.Task (Ordinary.Name m S) n) (J : Selection m)
    (costs : Fin m → ℤ) : Reprice.Task (Ordinary.Name m S) n :=
  { σ with toll := Sum.elim (pairFee J costs) (fun _ => 0)
           even := by
             rintro (i|j)
             · change pairFee J costs i % 2 = 0
               rw [pairFee]
               split <;> omega
             rfl }

def corrected (m : ℕ) (answer : Answer) (addr : Addr) (bits : Mem Bool) : Answer :=
  (togglePairs m answer.1 addr bits,answer.2)

structure Released (K : Mat F d m) (costs : Fin m → ℤ) (L : Prices d h)
    (J₀ J₁ visible : Selection m) (answer : Answer) (y : Reentry F)
    (σ : Reprice.Task (Ordinary.Name m (chosen d answer.2)) y.width)
    (p s : Fin y.width → ℤ) (C : Matrix (Fin y.width) (Fin y.width) F) : Prop where
  feasible : Feasible K costs L J₁ (chosen d answer.2)
  value : cost costs J₁ = cost costs J₀
  untouched : J₁ ∩ visible = J₀ ∩ visible
  light : ∀ i, (Restart.Units σ i).val < y.source.rows
  listed : Branched.Names (Branched.layout σ) y.addr
  marks : Restart.Marks σ y.flags
  mask : Branched.Masks answer J₁ (chosen d answer.2)
  uniform : Restart.UniformGate σ y.source.rows
  orientation : ∀ i, s ((Branched.layout σ).leg (i,false)) = 1 ↔ i ∈ J₁
  twin : Twin (Branched.layout σ) s
  basis : Branched.BaseForm K J₁ (chosen d answer.2) (Branched.layout σ) C
  fees : Rates (Branched.layout σ) J₁ costs L p
  signed : ∀ i, σ.toll (.inl i) = pairFee J₁ costs i

/-! Transfer the dual lower bound using the actual weight of the recovered output. -/
theorem same_weight_feasible (feas : Feasible K costs L J₀ S) (basis : Completed K J S)
    (fee : cost costs J = cost costs J₀) : Feasible K costs L J S := by
  refine ⟨basis,feas.odd,fun Y T sub p => ?_⟩
  have b := feas.lower Y T sub p
  rwa [slack_formula sub,fee,← slack_formula sub]

theorem Atlas.Sound.keeps_visible
    (snd : o.Sound K costs L J σ₁ e₁ D X φ₁ φ₁ p₁ q₁ (signs t₁) P₂ G₁ C₂)
    (h : Z₁.Perm ((Branched.layout σ₁).order changes))
    (hidden : ∀ i ∈ Z₁, i ∈ X.hidden) :
    (J ∆ changes) ∩ o.visible = J ∩ o.visible := by
  ext i
  by_cases v : i ∈ o.visible
  · have off : i ∉ changes := by
      intro t
      exact snd.visible_iff.mp v (hidden _ (h.mem_iff.mpr
        ((Branched.layout σ₁).real.mpr ⟨i,t,false,rfl⟩)))
    simp [mem_symmDiff,off]
  simp [v]

end NR53.Wedge.Spin.Deferred.Ledger
