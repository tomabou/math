import NR53.CollectJob
import NR53.FoldRead

/-! The logical subsequence between two physical packet counts, stable under further appends. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
open Spin.Fold
variable {xs ys zs : List (Slip F (Fin n))}

structure Chain (n : ℕ) (b₀ b₁ : Replace.Packet F) (xs : List (Slip F (Fin n))) : Prop where
  size : b₁.1 = b₀.1 + xs.length
  grows : Prefix b₀ b₁
  reads : ∀ y, Prefix b₁ y → Read (Branched.orderTag n y) b₀.1 xs

theorem Chain.nil (b : Replace.Packet F) : Chain n b b [] := ⟨rfl,.refl b,fun _ _ => trivial⟩

theorem Chain.next (f : Chain n b₀ b₁ xs) (g : Chain n b₁ b₂ ys) :
    Chain n b₀ b₂ (ys++xs) := by
  refine ⟨by rw [g.size,f.size,List.length_append];omega,f.grows.trans g.grows,?_⟩
  intro y h
  rw [read_append,← f.size]
  exact ⟨g.reads y h,f.reads y (g.grows.trans h)⟩

def flag (a : Fin n → Fin n) (j : Fin n) (d : Plate F n) (t : ℕ) : Slip F (Fin n) :=
  ⟨part a j,j,d.price j,t,vector j d (part a j)⟩

theorem Chain.push (f : Chain n b₀ b₁ xs) (m : AtHead z a p h S j d t) :
    Chain n b₀ (Collect.push z b₁) (flag a j d t :: xs) := by
  refine ⟨?_,f.grows.trans (Prefix.append _ _),?_⟩
  · change b₁.1+1 = _
    rw [f.size,List.length_cons,add_assoc]
  · intro y h
    rw [Read,← f.size]
    exact ⟨has_iff.mpr (m.entry (s:=p) (π:=p) (A₀:=LinearEquiv.refl _ _) h),
      f.reads y ((Prefix.append _ _).trans h)⟩

def ShowsFirst (xs : List (Slip F (Fin n))) (j : Fin n) (L : Set (Fin n)) :=
  ∃ m ys, Fold.fold xs = m::ys ∧ m.center = j ∧ m.domain = L

theorem shows_cons (m : Slip F (Fin n)) (xs : List (Slip F (Fin n))) :
    ShowsFirst (m::xs) m.center m.domain := by
  unfold ShowsFirst
  rw [Fold.fold]
  cases Fold.fold xs with
  | nil => exact ⟨_,_,rfl,rfl,rfl⟩
  | cons b ys =>
    rw [Fold.insert]
    split
    next e => exact ⟨_,_,rfl,e.1.symm,e.2.symm⟩
    exact ⟨_,_,rfl,rfl,rfl⟩

def Exposes (a : Fin n → Fin n) (S : Set (Fin n)) (h : Fin n → Pile F)
    (xs : List (Slip F (Fin n))) :=
  ∀ j, S = {j} → a j = j → 0 < (h j).2.1 → ShowsFirst xs j (part a j)

theorem covers_none (m : Under (a ⁻¹' S) xs) (e : S = ∅) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons b xs =>
    have t := m b (List.mem_cons_self ..)
    have y := t.2 t.1
    rw [e] at y
    exact False.elim y

theorem one_group (q : j ∈ S) (g : Under (a ⁻¹' (S \ {j})) ys) :
    Exposes a S h (ys ++ flag a j d t :: xs) := by
  intro k e _ _
  have b : j = k := show j ∈ ({k} : Set (Fin n)) from e ▸ q
  subst k
  have y := covers_none g (by rw [e];simp)
  rw [y,List.nil_append]
  exact shows_cons _ _

end NR53.Phys.Reader.Collect
