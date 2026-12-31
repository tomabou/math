import NR53.RouteSpan

/-! Which axes a postorder interval can already have consumed. An ordinary pair need not have a positive record. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
namespace Spin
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
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}
variable {κ : Archive F I} {g : ℕ → Form F (I → F)} {a₀ a₁ m n : ℕ}

section

set_option linter.unusedSectionVars false

namespace Archive
def Seen (κ : Archive F I) (n : ℕ) (i j : I) :=
  ∃ a < n, κ.zone a i ∧ κ.zone a j

def Fresh (κ : Archive F I) (n : ℕ) (L : Set I) :=
  ∀ a < n, ∀ i ∈ L, ¬κ.zone a i

theorem Fresh.sub (u : κ.Fresh n L) (e : J ⊆ L) : κ.Fresh n J :=
  fun _ h _ v => u _ h _ (e v)

theorem Fresh.next (u : κ.Fresh o (L ∪ J)) (e : Disjoint L J) (f : κ.Span o m L) :
    κ.Fresh m J := by
  intro a h i v y
  rcases lt_or_ge a o with t|t
  · exact u _ t _ (.inr v) y
  exact Set.disjoint_left.mp e (f.inside _ t h _ y) v

theorem Seen.mono (m : κ.Seen o i k) (d : o ≤ n) : κ.Seen n i k := by
  obtain ⟨a,x,u,v⟩ := m
  exact ⟨a,x.trans_le d,u,v⟩

theorem Seen.swap (m : κ.Seen o i k) : κ.Seen o k i := by
  obtain ⟨a,x,u,v⟩ := m
  exact ⟨a,x,v,u⟩

theorem Span.past (u : κ.Span o n L) (d : κ.Fresh o L)
    (a : i ∈ L) (v : κ.Seen n i k) : k ∈ L := by
  obtain ⟨b,t,x,y⟩ := v
  exact u.inside _ (le_of_not_gt fun h => d b h _ a x) t k y

end Archive

theorem Taped.kins (e : Taped κ.Known r o α π p s P₀ A₀)
    (a : o ≤ m) (b : m < o+α.nodes) (u : κ.zone m i) (v : κ.zone m k) :
    α.together i k := by
  induction e with
  | void | pair => simp only [Structure.nodes] at b; omega
  | @merge o α β _ _ _ _ _ _ _ g f _ x y =>
    rw [Structure.nodes,← Nat.add_assoc] at b
    rcases lt_or_ge m (o+α.nodes) with t|t
    · exact .inl (x a t)
    exact .inr (y t b)
  | @raise o α _ _ _ _ _ _ _ _ _ _ g _ _ _ _ _ _ _ _ d x =>
    rw [Structure.nodes,← Nat.add_assoc] at b
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with t|t
    · subst m
      exact ⟨(d.area _).mp u,(d.area _).mp v⟩
    exact Structure.member (x a t)
  | adjust _ _ _ x => exact x a b

theorem Taped.past (e : Taped κ.Known r o α π p s P₀ A₀)
    (d : κ.Fresh o α.zone) (a : i ∈ α.zone) (v : κ.Seen (o+α.nodes) i k) :
    α.together i k := by
  obtain ⟨b,t,x,y⟩ := v
  exact e.kins (le_of_not_gt fun h => d b h _ a x) t x y

end

/-! An archived forest with the computed contact form specified at every positive record. -/
section

set_option linter.unusedSectionVars false

namespace Archive

def Readout (κ : Archive F I) (g : ℕ → Form F V) (n : ℕ) (L : Set I) (A : Form F V) :=
  ∀ i ∈ L, ∀ k ∈ L, (if κ.Seen n i k then 0 else (g n).val (axis F i) (axis F k)) =
    A.val (axis F i) (axis F k)

end Archive

inductive Routed (κ : Archive F I) (recall : ℕ → Set I → Form F V → Prop) (r : Bool) :
    ℕ → Structure I → (I → ℤ) → (I → ℤ) → (I → ℤ) → FamilyOut F I → Op → Prop
  | void {o : ℕ} {π p s : I → ℤ} : Routed κ recall r o .void π p s (neutral F I) (LinearEquiv.refl _ _)
  | pair {o : ℕ} {i j : I} {π p s : I → ℤ} (ne : i ≠ j) (v : ∀ k ∈ ({j,i} : Set I), π k = p k)
      (odd : ∀ i, s i % 2 = 1) :
      Routed κ recall r o (.pair j i) π p s (leaf F p s j {j,i}) (LinearEquiv.refl _ _)
  | merge {o : ℕ} {α β : Structure I} {π p s : I → ℤ} {P₀ P₁ : FamilyOut F I} {A₀ A₁ : Op}
      (u : Routed κ recall r o α π p s P₀ A₀) (v : Routed κ recall r (o+α.nodes) β π p s P₁ A₁)
      (e : Disjoint α.zone β.zone) :
      Routed κ recall r o (.merge α β) π p s (combine P₀ P₁) (A₀.trans A₁)
  | raise {o : ℕ} {α : Structure I} {π p s : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op} {l : ℤ} {j : I} {v : I → F} {h : v j = 1}
      {A : Form F (I → F)}
      (child : Routed κ recall r o α π p s P₀ A₀)
      (pos : 0 < l) (held : j ∈ α.zone) (allow : Allowed p s j v)
      (legal : Legal p s A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
      (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
      (small : ∀ i ∉ α.zone, v i = 0)
      (range : r = true → ∀ i, v i ≠ 0 → p i - p j < 2*l)
      (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s
        (installed P₀ p A j v) (stars F j α.zone))
      (entry : κ.Known (o+α.nodes) α.zone π p s l j v (A₀.trans (liftAt A j v h)))
      (data : recall (o+α.nodes) α.zone A) :
      Routed κ recall r o (.stretchBy l α) π (stretch p j l) s (installed P₀ p A j v)
        (A₀.trans (liftAt A j v h))
  | adjust {o : ℕ} {α : Structure I} {π p s π' q t : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      (old : Routed κ recall r o α π p s P₀ A₀) (odd : ∀ i, s i % 2 = 1)
      (eq : ∀ i ∈ α.zone, π i = π' i ∧ p i = q i ∧ s i = t i) :
      Routed κ recall r o α π' q t P₀ A₀

variable {u₀ u₁ : ℕ → Set I → Form F (I → F) → Prop}

theorem Routed.map (e : Routed κ u₀ r o α π p s P₀ A₀)
    (x : ∀ a < κ.count, ∀ L A, (∀ i, κ.zone a i ↔ i ∈ L) → u₀ a L A → u₁ a L A) :
    Routed κ u₁ r o α π p s P₀ A₀ := by
  induction e with
  | void => exact .void
  | pair d v a => exact .pair d v a
  | merge _ _ d h f => exact .merge h f d
  | raise _ a b c d e v f g t y z l =>
    exact .raise l a b c d e v f g t y (x _ y.valid _ _ y.area z)
  | adjust _ t g y => exact .adjust y t g

theorem Routed.kept (e : Routed κ u₀ r o α π p s P₀ A₀) :
    Kept κ.Known r o α π p s P₀ A₀ := by
  induction e with
  | void => exact .void
  | pair d v a => exact .pair d v a
  | merge _ _ d h f => exact .merge h f d
  | raise _ a b c d e v f g t y _ l => exact .raise l a b c d e v f g t y
  | adjust _ t g y => exact .adjust y t g

end

end Spin

end NR53.Wedge
