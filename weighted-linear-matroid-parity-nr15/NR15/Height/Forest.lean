import NR15.Height.Lift

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Height

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}

/-- Simultaneous cancellation and price certificate over the archived
postorder. The size and shape of the cut family are unrestricted. -/
theorem forest (e : Kept κ.Known b₀ m α π p s P B) (o : ∀ i, s i % 2 = 1)
    (a : Pick α X) (v : Chosen κ cut α X) (b : Blank α H) (d : Safe α B H ρ)
    (θ : Option ℤ) :
    ∃ x, Preserved θ α π p ρ B X (score (beginAt κ) cut α m θ) x := by
  induction e generalizing X H θ with
  | void =>
    cases a
    exact ⟨_,unit _ _ _ _ (confined_id _ _)⟩
  | pair _ q _ =>
    exact ⟨_,pair a q _ _⟩
  | merge h k z ih ik =>
    cases a with
    | both f g =>
      have x := h.clean.built.confined
      have y := k.clean.built.confined
      obtain ⟨x',u⟩ := ih o f (v.left z g)
        (fun i j w => b i j (.inl w)) (d.left x y z) θ
      obtain ⟨y',w⟩ := ik o g (v.right z f)
        (fun i j w => b i j (.inr w)) (d.right x y z) θ
      exact ⟨_,both u w x y z f g⟩
  | @raise n α π p s P B l j v₀ r A h pos held allow legal off cross small _ _ entry ih =>
    cases a with
    | high a =>
      have u := h.clean.built.confined.thenOp (isolated (h:=r) held off small)
      obtain ⟨x,g⟩ := ih o a v cross (d.down b u) (cut (n+α.nodes))
      exact g.lift legal allow o pos r θ entry u b a v d held
  | adjust _ odd eq ih =>
    obtain ⟨x,u⟩ := ih odd a v b d θ
    exact ⟨x,adjust u a (fun i r => ⟨(eq i r).1,(eq i r).2.1⟩)⟩


end NR15.Height
