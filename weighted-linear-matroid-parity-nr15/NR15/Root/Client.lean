import NR15.Root.OrderedTrial

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}
  {S T Q U : Finset I}


variable {α β γ : Type} {ρ : I → ℕ}
abbrev Item (I α : Type) := α × Finset I
abbrev Cards (I α : Type) := List (Item I α)
abbrev Real (I α : Type) := Finset I → α → Prop
abbrev Tests (α : Type) := (α → Prop) → Prop
def Fail (p : α → Prop) (A : Cards I α) := ∀ v ∈ A, ¬p v.1
def Pass (R : Real I α) (p : α → Prop) (Q : Finset I) := ∃ v, R Q v ∧ p v
def Flagged (p : α → Prop) (A H : Cards I α) (v : Item I α) :=
  (∃ D, A = H ++ v :: D) ∧ Fail p H ∧ p v.1

structure Client (h : I → I) (ρ : I → ℕ) (R : Real I α) (P : Tests α) (A : Cards I α) :
    Prop where
  failed : ∀ p, P p → Fail p A → ∀ S, ¬Pass R p S
  found : ∀ p, P p → ∀ H v, Flagged p A H v → Pass R p v.2
  top : ∀ p, P p → ∀ H v, Flagged p A H v →
    ∀ S, Weak h ρ v.2 S → Pass R p S → S = v.2

structure Dealer (h : I → I) (ρ : I → ℕ) (R : Real I α) (P : Tests α) (A : Cards I α) :
    Prop extends Client h ρ R P A where
  stable : ∀ p, P p → ∀ H v, Flagged p A H v →
    ∀ q, P q → Fail q H → ∀ S, Weak h ρ v.2 S → Pass R q S → S = v.2 ∧ q v.1

def Split (h : I → I) (R : Real I α) (S : Real I β) :=
  ∀ X Y a b, R X a → S Y b → ∀ U V c d, R U c → S V d →
    ∀ ρ, Weak h ρ (X ∪ Y) (U ∪ V) → Weak h ρ X U ∧ Weak h ρ Y V

theorem split_of {R : Real I α} {R' : Real I β} (l : DNS.AllOrNone h S)
    (r : DNS.AllOrNone h T) (b : Disjoint S T) (u : ∀ X a, R X a → X ⊆ S)
    (v : ∀ Y a, R' Y a → Y ⊆ T) : Split h R R' := by
  intro X Y a₁ a₂ p q U V c d g m ρ w
  have f : Weak h ρ X ((U ∪ V) ∩ S) := w.left l (u _ _ p)
  have t := w
  rw [union_comm X] at t
  have k : Weak h ρ Y ((U ∪ V) ∩ T) := t.left r (v _ _ q)
  have j : (U ∪ V) ∩ S = U := by
    ext i
    rw [mem_inter,mem_union]
    have a := show i ∈ U → i ∈ S from fun e => u _ _ g e
    have c := show i ∈ V → i ∉ S from fun e e' => disjoint_left.mp b e' (v _ _ m e)
    tauto
  have e : (U ∪ V) ∩ T = V := by
    ext i
    rw [mem_inter,mem_union]
    have a := show i ∈ V → i ∈ T from fun e => v _ _ m e
    have c := show i ∈ U → i ∉ T from fun e e' => disjoint_left.mp b (u _ _ g e) e'
    tauto
  exact ⟨j ▸ f,e ▸ k⟩

variable {P : Tests α} {R : Real I α} {A : Cards I α}
  {P' : Tests β} {R' : Real I β} {B : Cards I β}

def Score : Tests (I → F) := fun p => ∃ f, ∀ z, p z ↔ f ⬝ᵥ z ≠ 0

theorem score_iff {A : Sequence I F} {p : (I → F) → Prop}
    (m : ∀ z, p z ↔ f ⬝ᵥ z ≠ 0) : Fail p A ↔ Lost f A := by
  simp only [Fail,Lost,m,ne_eq,not_not]

theorem won_score {R : Menu I F} {p : (I → F) → Prop}
    (m : ∀ z, p z ↔ f ⬝ᵥ z ≠ 0) : Pass R p S ↔ Won R f S := by
  simp only [Pass,Won,m]

theorem Ordered.dealer {R : Menu I F} {A : Sequence I F} (u : Ordered h ρ R A)
    (l : ∀ X y z, R X y → R X z → ∃ t : F, z = t • y) : Dealer h ρ R Score A := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rintro p ⟨a,b⟩ m X t
    exact u.skip _ ((score_iff b).mp m) X ((won_score b).mp t)
  · rintro p ⟨a,b⟩ H v ⟨⟨D,t⟩,g,n⟩
    exact (won_score b).mpr (u.found _ _ _ t _ ((score_iff b).mp g) ((b _).mp n))
  · rintro p ⟨a,b⟩ H v ⟨⟨D,t⟩,g,n⟩ X m y
    exact u.forward _ _ _ t _ ((score_iff b).mp g) ((b _).mp n) _ m ((won_score b).mp y)
  rintro p ⟨a,b⟩ H v ⟨⟨D,t⟩,g,n⟩ q ⟨a',b'⟩ c X m y
  exact (and_congr_right fun _ => (b' _).symm).mp
    (u.stable t ((score_iff b).mp g) ((b _).mp n) l ((score_iff b').mp c) m
      ((won_score b').mp y))

theorem Ordered.real {A : Sequence I F} (u : Ordered h ρ (Realizes K h S f) A) :
    Dealer h ρ (Realizes K h S f) Score A :=
  u.dealer (fun _ _ _ v g => v.2.gen _ g.2.rad g.2.orth)

end NR15.Root.Flag
