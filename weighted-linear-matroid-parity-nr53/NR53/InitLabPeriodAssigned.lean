import NR53.InitLabPeriodTerminals
import NR53.InitLabPeriodRange
import NR53.PrintLocal

/-! The price and owner at the bottom of a stack agree with the parent at every intermediate frame. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F} {w v : ℤ}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}

variable {t₁ : Palette n m}
def Assigned (t₁ : Palette n m) (π : Fin n → ℤ) (u : Fin n → Pile F)
    (j : Fin n) (L : Set (Fin n)) :=
  ∀ i ∈ L, ∀ k : Fin n, i ≠ k → savedName (u i) j.val 0 = k.val → t₁.honors π i k

theorem Assigned.previous (a₀ : Assigned t₁ π u j L) (g : B.Points u L)
    (d : B.Inside s j L P) (e : b ∈ centers B.pin L) :
    Assigned t₁ π B.old b (B.cell b) := by
  intro i y k v r
  have m := d.subset _ e y
  have a := g.exists_at i m
  apply a₀ _ m _ v
  rw [savedName,ite_eq_right a.ne]
  have t := g.from_old _ m
  rw [savedName,t.height,Pile.pop] at r
  by_cases c : 0 = (u i).2.1 - 1
  · rw [ite_eq_left c] at r
    have l := (g.head i m).trans ((congrArg Fin.val y).trans r)
    simpa only [Pile.top,Pile.datum,← c] using l
  rw [ite_eq_right c,t.cells _ (show 0 < (B.old i).2.1 from by
    rw [t.height];exact Nat.pos_of_ne_zero (Ne.symm c))] at r
  exact r

theorem Assigned.base (a₀ : Assigned t₁ π u j L) (d : Past u π p j L)
    (g : j ∈ L) (o : ∃ i ∈ L, i ≠ j) (e : ∀ i ∈ L, (u i).1 = 0) :
    Certified t₁.keys p s u j L (t₁.terminal F p s j L) := by
  apply t₁.available g o e
  intro i v f
  have h := a₀ i v j f (ite_eq_left ((d i v).1.head.mp (e i v)).symm)
  unfold Palette.honors at h ⊢
  rwa [d.leaf e _ v,d.leaf e _ g] at h

end NR53.Branched.Rescan.Period
