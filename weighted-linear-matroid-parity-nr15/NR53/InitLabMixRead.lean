import NR53.WideLabUpperKeep
import NR53.TieLabCompatible
import NR53.OneSideGroup
import NR53.FoldLedger
import NR53.FoldRead

/-! Compression preserves both directions of incidence and all oriented terminal predicates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Mixed
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold NR53.Wedge.Spin.Deferred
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
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ ρ' : I → I}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {v' : I → F} {l' : ℤ} {h' : v' j = 1} {o : ℕ}
variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}
variable {A₂ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {d₀ d₁ d₂ d₃ : Upper I} {κ : Archive F I}

section

def Tests (r : I → I → Prop) (t : ℤ → Structure I → Prop) : Upper I → Prop
  | .real α => α.Pairs r
  | .cut l α => t l α
  | .merge d e => Tests r t d ∧ Tests r t e
  | .rise _ d => Tests r t d

structure Across (d₀ d₁ : Upper I) : Prop where
  shape : ByOwner.Compatible d₀.full d₁.full
  hidden : d₁.hidden = d₀.hidden
  labels : ∀ r t, Tests r t d₀ → Tests r t d₁

namespace Across

theorem zone (m : Across d₀ d₁) : d₁.zone = d₀.zone := m.shape.zone

theorem refl : Across d₀ d₀ := ⟨.refl,rfl,fun _ _ h => h⟩

theorem trans (m : Across d₀ d₁) (n : Across d₁ d₂) : Across d₀ d₂ :=
  ⟨m.shape.trans n.shape,n.hidden.trans m.hidden,fun r t h => n.labels _ _ (m.labels r t h)⟩

theorem both (m : Across d₀ d₁) (n : Across d₂ d₃) :
    Across (.merge d₀ d₂) (.merge d₁ d₃) :=
  ⟨m.shape.both n.shape,by rw [Upper.hidden,Upper.hidden,m.hidden,n.hidden],
    fun _ _ h => ⟨m.labels _ _ h.1,n.labels _ _ h.2⟩⟩

theorem lift (m : Across d₀ d₁) : Across (.rise l d₀) (.rise l d₁) :=
  ⟨m.shape.lift,m.hidden,m.labels⟩

theorem left : Across (.merge d₀ (.real .void)) d₀ :=
  ⟨.left,by simp [Upper.hidden],fun _ _ e => e.1⟩

theorem right : Across (.merge (.real .void) d₀) d₀ :=
  ⟨.right,by simp [Upper.hidden],fun _ _ e => e.2⟩

theorem join : Across (.rise l' (.rise l d₀)) (.rise (l+l') d₀) :=
  ⟨.join,rfl,fun _ _ e => e⟩

theorem real_merge : Across (.real (.merge α β)) (.merge (.real α) (.real β)) :=
  ⟨.refl,by simp [Upper.hidden],fun _ _ e => e⟩

theorem real_lift : Across (.real (.stretchBy l α)) (.rise l (.real α)) :=
  ⟨.refl,rfl,fun _ _ e => e⟩

end Across

end

/-! A virtual leaf is terminal for postorder data. Its stored interior and length remain exactly the original ones. -/
inductive Logbook :
    List (Slip F I) → Upper I → (I → I) → (I → ℤ) → (I → ℤ) → (I → ℤ) →
      FamilyOut F I → Op → Prop
  | void {ρ : I → I} {π p s : I → ℤ} :
      Logbook [] (.real .void) ρ π p s (neutral F I) (LinearEquiv.refl _ _)
  | pair {i j : I} {ρ : I → I} {π p s : I → ℤ}
      (ne : i ≠ j) (v : ∀ k ∈ ({j,i} : Set I), π k = p k) (odd : ∀ i, s i % 2 = 1) :
      Logbook [] (.real (.pair j i)) ρ π p s (leaf F p s j {j,i}) (LinearEquiv.refl _ _)
  | cut {α : Structure I} {ρ : I → I} {π p s : I → ℤ} {l : ℤ} {j : I}
      (pos : 0 < l) (pin : j ∈ α.zone) (names : ∀ i ∈ α.zone, ρ i = j)
      (v : ∀ i ∈ α.zone, π i = p i) (odd : ∀ i, s i % 2 = 1) :
      Logbook [] (.cut l α) ρ π p s (leaf F p s j α.zone) (LinearEquiv.refl _ _)
  | merge {xs ys : List (Slip F I)} {c d₀ : Upper I} {ρ : I → I} {π p s : I → ℤ} {P₀ P₁ : FamilyOut F I} {A₀ A₁ : Op}
      (u : Logbook xs c ρ π p s P₀ A₀) (v : Logbook ys d₀ ρ π p s P₁ A₁)
      (e : Disjoint c.zone d₀.zone) (a : c.zone.Nonempty) (b : d₀.zone.Nonempty) :
      Logbook (ys++xs) (.merge c d₀) ρ π p s (combine P₀ P₁) (A₀.trans A₁)
  | raise {xs : List (Slip F I)} {c : Upper I} {ρ : I → I} {π p s : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      {l : ℤ} {j : I} {v : I → F} {h : v j = 1} {A : Form F (I → F)}
      (child : Logbook xs c ρ π p s P₀ A₀)
      (pos : 0 < l) (held : j ∈ c.zone) (allow : Allowed p s j v)
      (legal : Legal p s A) (off : ∀ i ∉ c.zone, A.val (axis F i) = 0)
      (cross : ∀ i k, c.full.together i k → A.val (axis F i) (axis F k) = 0)
      (small : ∀ i ∉ c.zone, v i = 0)
      (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s
        (installed P₀ p A j v) (stars F j c.zone)) :
      Logbook (⟨c.zone,j,p j,l,v⟩::xs) (.rise l c) ρ π (stretch p j l) s (installed P₀ p A j v)
        (A₀.trans (liftAt A j v h))
  | adjust {xs : List (Slip F I)} {c : Upper I} {ρ ρ' : I → I} {π p s π' q t : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      (old : Logbook xs c ρ π p s P₀ A₀) (odd : ∀ i, s i % 2 = 1)
      (eq : ∀ i ∈ c.zone, π i = π' i ∧ p i = q i ∧ s i = t i ∧ ρ i = ρ' i) :
      Logbook xs c ρ' π' q t P₀ A₀

def Holds (xs : List (Slip F I)) (d₀ : Upper I) (ρ : I → I) (π p s : I → ℤ)
    (P₀ : FamilyOut F I) (A₀ : Op) :=
  ∃ d₁ Q₀, Logbook xs d₁ ρ π p s Q₀ A₀ ∧ Across d₀ d₁ ∧ Parallel Q₀ P₀

/-! Readback of a mixed logbook reconstructs the exposed operator with the prescribed offsets. -/
theorem Logbook.clean (m : Logbook xs d₀ ρ π p s P₀ A₀) : Upper.Clean false d₀ ρ π p s P₀ A₀ := by
  induction m with
  | void => exact .real .void
  | pair d e a => exact .real (.pair d e a)
  | cut d k a b c => exact .cut d k a b c
  | merge _ _ e _ _ a b => exact .merge a b e
  | raise _ z d e u f c g x a => exact .raise a z d e u f c g (by simp) x
  | adjust _ d e a => exact .adjust a d e

theorem Logbook.length (m : Logbook xs d₀ ρ π p s P₀ A₀) : xs.length = d₀.nodes := by
  induction m with
  | void | pair | cut => rfl
  | merge _ _ _ _ _ a b => simp only [List.length_append,a,b,Upper.nodes,add_comm]
  | raise _ _ _ _ _ _ _ _ _ a => simp only [List.length_cons,a,Upper.nodes]
  | adjust _ _ _ a => exact a

theorem Logbook.under (m : Logbook xs d₀ ρ π p s P₀ A₀) : Under d₀.zone xs := by
  induction m with
  | void | pair | cut => simp [Under]
  | merge _ _ _ _ _ a b =>
    intro c z
    rcases List.mem_append.mp z with e|e
    · exact ⟨(b _ e).1,(b _ e).2.trans Set.subset_union_right⟩
    exact ⟨(a _ e).1,(a _ e).2.trans Set.subset_union_left⟩
  | raise _ _ h _ _ _ _ _ _ a =>
    intro c z
    rcases List.mem_cons.mp z with rfl|t
    · exact ⟨h,Set.Subset.refl _⟩
    exact a _ t
  | adjust _ _ _ a => exact a

theorem Logbook.absent (m : Logbook xs d₀ ρ π p s P₀ A₀) (e : ¬d₀.zone.Nonempty) :
    d₀ = .real .void ∧ xs = [] ∧ A₀ = LinearEquiv.refl _ _ ∧ P₀ = neutral F I := by
  induction m with
  | void => exact ⟨rfl,rfl,rfl,rfl⟩
  | @pair i j => exact (e ⟨j,by simp [Upper.zone,Upper.full,Structure.zone]⟩).elim
  | cut _ h => exact (e ⟨_,h⟩).elim
  | merge _ _ _ b _ _ _ => exact (e (b.mono Set.subset_union_left)).elim
  | raise _ _ h => exact (e ⟨_,h⟩).elim
  | adjust _ _ _ a => exact a e

theorem Logbook.spans (m : Logbook xs d₀ ρ π p s P₀ A₀) (b : a ∈ xs) (q : a.domain = d₀.zone) :
    ∀ i k, i ∈ d₀.zone → k ∈ d₀.zone → d₀.full.together i k := by
  induction m with
  | void | pair | cut => simp at b
  | merge f g d u v _ _ => exact (strict_both f.under g.under d u v b q).elim
  | raise => exact fun _ _ i k => ⟨i,k⟩
  | adjust _ _ _ a => exact a b q

theorem Logbook.kept (m : Logbook xs d₀ ρ π p s P₀ A₀) (e : Read κ o xs) :
    Upper.Kept κ.Known false o d₀ ρ π p s P₀ A₀ := by
  induction m generalizing o with
  | void => exact .real .void
  | pair a b c => exact .real (.pair a b c)
  | cut d k a b c => exact .cut d k a b c
  | merge g _ d _ _ x y =>
    rw [read_append,g.length] at e
    exact .merge (x e.2) (y e.1) d
  | raise g p h u a f c s m x =>
    rw [Read,g.length] at e
    exact .raise (x e.2) p h u a f c s (by simp) m (has_iff.mp e.1)
  | adjust _ u h x => exact .adjust (x e) u h

end NR53.Wedge.Spin.Deferred.Mixed
