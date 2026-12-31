import NR53.DuoBound
import NR53.DuoAppend

/-! Correctness of the six-record reduction under every node of a forest, including retunings. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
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
variable {v' : I → F} {l' : ℤ} {h' : v' j = 1} {o : ℕ}
namespace Fold
variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}
variable {m : I} {f₀ : I → F}
variable {R S : Four F}
variable {a₀ b₀ : I}
variable {r₀ r₁ u₀ : ℤ}
variable [DecidableEq F]

theorem Ledger.cut (g : Ledger (a::xs) α π p s P₀ A₀)
    (r : α.zone = a.domain) (o : ∀ i, s i % 2 = 1) (u : α.uniform s)
    (t : ∀ i j, a.domain = {i,j} → xs.length ≤ 6) :
    ∃ β, Similar α β ∧ Ledger (spliceTwo a xs) β π p s P₀ A₀ := by
  cases xs with
  | nil => exact ⟨_,.refl,g⟩
  | cons b xs =>
    rw [spliceTwo]
    split
    next e =>
      have h := t _ _ e.2.2.1
      rw [List.length_cons] at h
      have z : xs.length ≤ 5 := by omega
      rw [List.drop_eq_nil_of_le z,List.take_of_length_le z,List.append_nil]
      exact g.refactor e.2.1 (r.trans e.2.2.1) o u
    exact ⟨_,.refl,g⟩

theorem Ledger.trimmed (g : Ledger xs α π p s P₀ A₀)
    (o : ∀ i, s i % 2 = 1) (u : α.uniform s) (m : Firm xs) :
    ∃ β, Similar α β ∧ Ledger (short xs) β π p s P₀ A₀ := by
  induction g with
  | void => exact ⟨_,.refl,.void⟩
  | pair a b c => exact ⟨_,.refl,.pair a b c⟩
  | merge a b d v w x y =>
    rw [Structure.uniform] at u
    obtain ⟨α',e,r⟩ := x o u.1 m.both.2
    obtain ⟨β',f,t⟩ := y o u.2 m.both.1
    rw [short_append b.under a.under d.symm]
    exact ⟨_,e.both f,.merge r t (by rw [e.zone,f.zone];exact d)
      (by rw [e.zone];exact v) (by rw [f.zone];exact w)⟩
  | @raise xs α π p s P₀ A₀ l k v h A child pos held allow legal off cross small all x =>
    obtain ⟨β,e,r⟩ := x o u m.2
    have q := Ledger.raise (h:=h) r pos (e.zone.symm ▸ held) allow legal
      (by rw [e.zone];exact off) (fun _ _ t => cross _ _ (e.cross t))
      (by rw [e.zone];exact small) (by rw [e.zone];exact all)
    rw [e.zone] at q
    obtain ⟨γ,f,a⟩ := q.cut e.zone o (e.flat u) (by
      intro i j w
      change α.zone = {i,j} at w
      exact short_six (i:=i) (j:=j) (by rw [← w]; exact (child.pair_all w).1)
        (by rw [← w];exact child.under) m.2)
    exact ⟨_,e.lift.trans f,a⟩
  | @adjust xs α π p s π' q t P₀ A₀ old odd eq ih =>
    have a : α.uniform s := u.congr (fun i g => (eq i g).2.2.symm)
    obtain ⟨β,e,r⟩ := ih odd a m
    exact ⟨_,e,.adjust r odd (by rw [e.zone];exact eq)⟩
end Fold
end Spin
end NR53.Wedge
