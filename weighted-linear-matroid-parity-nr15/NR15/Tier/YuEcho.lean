import NR53.WideLabUpperWaveReady
import NR15.Tier.YtEcho
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
namespace Upper
variable {c d₀ : Upper I} {ρ ρ' φ φ' : I → I}
variable {W : List I} {H K : Form F (I → F)} {Δ : Set I}
variable {J₀ J₁ C : Form F (I → F)} {R₀ R₁ : FamilyOut F I}
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {σ : Session F I}
open scoped Classical

open NR15.Tier.Track

section
open NR53.Postorder NR53.Nested
variable {j₀ : NR53.Postorder.Job F} {e : I ≃ Fin j₀.width}
variable (d₁ : Attached j₀ e r c ρ π p s P₀ A₀ A Δ)

include d₁

theorem Attached.updatedEcho
    (good : Kept (Echoing Δ (j₀.archive e).Known) r 0 c ρ π p s P₀ A₀) (m : W.Nodup) (u : ∀ i ∈ W, i ∉ c.zone)
    (h₀ : P₀ w b x y) (a : w+weight p W = 0)
    (v : vac (A.C (term F W.reverse * x)) ≠ 0) (ch : Chose Δ c.zone A₀ x) :
    ∃ ρ' Z q P₁ A₁ C H,
      Installed (j₀.session e) c ρ ρ' π p s A₀ A w b x Z W q P₁ A₁ C H ∧
      Kept (j₀.next e).Known true 0 c ρ' (twist (Z++W) π) q (twist (Z++W) s) P₁ A₁ ∧
      (∀ i ∈ c.zone, j₀.output.2.1 (e i).val = q i) ∧
      Kept (EchoingWithin Δ c.hidden (j₀.next e).Known) true 0 c ρ' (twist (Z++W) π) q (twist (Z++W) s) P₁ A₁ := by
  obtain ⟨ρ',Z,q,P₁,A₁,C,H,g,marked⟩ :=
    (good.prepareEcho d₁.cross (d₁.readable.feed d₁.masks)).reversedEcho d₁.odd d₁.same d₁.legal m u h₀ a v ch (d₁.readable.initial _)
  refine ⟨ρ',Z,q,P₁,A₁,C,H,g,g.saved.again,?_,
    marked.applyCheck (fun _ _ _ _ _ _ _ _ _ v => ⟨Job.written v.1,v.2⟩)⟩
  intro i t
  rw [NR53.Postorder.Job.final_charge,d₁.length]
  exact g.balanced.prices i t

end
end Upper
end NR53.Wedge.Spin.Deferred

namespace NR53.Branched.UpperFile
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
namespace Wave
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}

open NR15.Tier.Track
/-! The selected exposure and its visible exchange use the same physical program. -/
section
variable (d : Ready x r c root ρ π p s P₀ A₀ A Δ W)

include d

theorem Ready.actEcho
    (good : Upper.Kept (Echoing Δ (orderTag x.width x.old).Known) r 0 c ρ π p (signs s) P₀ A₀)
    (h₀ : P₀ w b t y) (a : w+weight p W = 0)
    (h : vac (A.C (term F W.reverse * t)) ≠ 0) (ch : Chose Δ c.zone A₀ t) :
    ∃ root' ρ' Z q P₁ A₁ C H,
      Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p (signs s) A₀ A
        w b t Z W q P₁ A₁ C H ∧
      Next x c root' ρ' (twist (Z++W) π) q (switched s (Z++W)) P₁ A₁ C H ∧
      (∀ i, root (root' i) = root i) ∧ (∀ i ∉ c.hidden, root' i = root i) ∧
      Upper.Kept (EchoingWithin Δ c.hidden (orderTag x.width x.answer.1.2).Known)
        true 0 c ρ' (twist (Z++W) π) q (signs (switched s (Z++W))) P₁ A₁ := by
  obtain ⟨ρ',Z,q,P₁,A₁,C,H,g,k,u,marked⟩ := Upper.Attached.updatedEcho (I:=Fin x.width) d.attached good d.unique d.outside h₀ a h ch
  have e := g.reversal
  have sel := e.mask ch
  have y₀ : Refill.Repoint.InputOK x.nextLabels root c Z := by
    refine ⟨rfl,d.fixed,d.names,d.virtual,?_⟩
    intro i
    exact (d.picks _).trans ((show i ∈ Δ ↔ i ∈ c.zone ∧ i ∈ Δ from
      ⟨fun h => ⟨d.contained h,h⟩,And.right⟩).trans (sel i).symm)
  obtain ⟨root',v,j,f,b,r⟩ := y₀.result d.labels e.changes d.tape.clean.build
  have flip : Flip.Correct x.flipArg (Spin.physical (forestForm A A₀)) s (Z++W) :=
    ⟨d.values,d.marked sel,e.nodup,e.regular⟩
  have out := Flip.correct flip e.pivoted ((H.plus (forestForm C A₁)).table_alt _)
  have p₁ := e.display
  have h₁ := e.residue
  have s₁ := e.uniform
  obtain ⟨lasting,fee⟩ := d.lasting.across d.leaves e.changes d.outside
  erw [← orientation s (Z++W)] at p₁ h₁ s₁ fee lasting k marked
  obtain ⟨m₁,m₂⟩ := separate d.labels y₀ p₁ h₁ out
  refine ⟨root',ρ',Z,q,P₁,A₁,C,H,g,⟨k,d.length,p₁,s₁,m₁,m₂,?_,u,j,f,v,fee,lasting⟩,b,r,marked⟩
  funext i
  change x.raised i.val = _
  rw [raised,tab_in _ _ i.isLt]
  simp [d.marked sel,d.fees,twist]

end
end Wave
end NR53.Branched.UpperFile
