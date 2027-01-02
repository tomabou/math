import NR15.Parity.Map
import NR15.Bridge.Read
import NR15.Parity.Region
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Parity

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

open NR15.Height
variable {c₁ c₂ : I → I} {f : (I → F) →ₗ[F] (I → F)}
variable {T U : List I}


variable {J : Type} [DecidableEq J] [Fintype J]
  {H₀ : Form F (J → F)} {p₀ s₀ : J → ℤ}
  {φ : (I → F) →ₗ[F] (J → F)} {Z₀ : List J}

/-- A lower bound on the price of each classwise even test seen at the old boundary. -/
def Respond (H₀ : Form F (J → F)) (Z₀ : List J) (p₀ : J → ℤ)
    (H : Form F (I → F)) (φ : (I → F) →ₗ[F] (J → F)) (p : I → ℤ) (c : I → I) :=
  ∀ {w : ℤ} {x : D}, Span c p w [] x → Bridge.read H₀ H φ Z₀ x ≠ 0 →
    0 ≤ w + 5 * weight p₀ Z₀

theorem first (a : Legal p₀ s₀ H₀) (b : Legal p s H) (h : Bridge.Narrow φ p p₀) :
    Respond H₀ Z₀ p₀ H φ p c₁ := by
  intro w x r v
  induction r with
  | zero => simp at v
  | @add x _ _ _ i j =>
    rw [map_add] at v
    by_cases e : Bridge.read H₀ H φ Z₀ x = 0
    · apply j;simpa [e] using v
    exact i e
  | scale c _ i => apply i;intro e;simp [e] at v
  | atom X _ _ k =>
    have := Bridge.receive a b h v
    omega

def extra (A H : Form F (I → F)) : Form F (I → F) :=
  ⟨A.val-H.val,fun x => by simp [A.alt,H.alt]⟩

theorem split_read (H₀ : Form F (J → F)) (Z₀ : List J)
    (A H : Form F (I → F)) (φ : (I → F) →ₗ[F] (J → F))
    (f : (I → F) →ₗ[F] (I → F)) (x : D) :
    Bridge.read H₀ A (φ.comp f) Z₀ x =
      Bridge.read H₀ H φ Z₀ (push f ((extra A (H.pull f)).C x)) := by
  have e : ((extra A (H.pull f)).plus (H.pull f)).C x = A.C x := by
    apply (entire x).form_eq
    intro i _ j _
    exact sub_add_cancel (A.val (axis F i) (axis F j)) ((H.pull f).val (axis F i) (axis F j))
  change observe H₀ Z₀ ((pairing H₀).symm (push (φ.comp f) (A.C x))) =
    observe H₀ Z₀ ((pairing H₀).symm (push φ (H.C (push f _))))
  rw [Bridge.through,Form.natural,← Form.combine,e]

theorem Respond.lower (r : Respond H₀ Z₀ p₀ H φ p c₁)
    (a : ∀ i j, c₂ i = c₂ j → c₁ i = c₁ j)
    (b : LocalMap c₁ q s f) (m : LocalForm c₁ q (extra A (H.pull f)))
    (z : ∀ X : List I, Same c₁ X [] → X.Nodup → weight p X ≤ weight s X) :
    Respond H₀ Z₀ p₀ A (φ.comp f) q c₂ := by
  intro w x h v
  rw [split_read] at v
  apply r _ v
  have t := ((h.ascend a).contract m).send b
  clear v
  generalize push f ((extra A (H.pull f)).C x) = y at t ⊢
  induction t with
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | scale c _ a => exact a.scale c
  | atom X m e l =>
    have := z X e m
    exact .atom X m e (by omega)


theorem charge (e : Kept κ.Known b₀ m α π p s P B) (o : ∀ i, s i % 2 = 1)
    (a : Pick α X) (g : Chosen κ cut α X) (b : Blank α H) (d : Height.Safe α B H ρ)
    (h : Respond H₀ Z₀ p₀ H φ p c₁) (z : ∀ i j, α.together i j → c₁ i = c₁ j)
    (v : Bridge.read H₀ H φ Z₀ (raw B X) ≠ 0)
    (r : ∀ Y, Below α ρ X Y → Bridge.read H₀ H φ Z₀ (raw B Y) = 0) :
    score (beginAt κ) cut α m none ≤ 5*(weight π X + weight p₀ Z₀) + excess X + 8 := by
  obtain ⟨x,u⟩ := grove e o a g b d z
  have y : Bridge.read H₀ H φ Z₀ x ≠ 0 := (u.basic.exact _ r).trans_ne v
  have k := h u.even y
  unfold budget at k
  omega


end NR15.Parity
