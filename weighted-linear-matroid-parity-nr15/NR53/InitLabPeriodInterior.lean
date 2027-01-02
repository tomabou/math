import NR53.InitLabPeriodTaggedTree
import NR53.PageArchive

/-! The full ambient matrix is graded. It vanishes on each child class, including every inactive class. -/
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
open Recovery Recovery.Groups
variable {o : Mem Packing.Info} {val : Mem ℤ} {l₀ : Mem Pointer} {g₀ : Grid F}

namespace OpenCard
variable (c : OpenCard B a γ s p u j L t P)
include c

theorem live_iff (i) : (a.hubs B L).ofAxis i ∈ a.active L ↔ i ∈ L := c.split.owns i

theorem zero : (a.hubs B L).NoInside (a.family B L).B := by
  intro i k e
  have n : a.pin i = a.pin k := congrArg Subtype.val e
  change tightMatrix B.price (wall B L) i k = 0
  unfold tightMatrix
  rw [of_apply]
  split
  · by_cases v : i ∈ L
    · have m := (c.live_iff k).mp (e ▸ (c.live_iff i).mpr v)
      rw [wall_at v m]
      exact c.inside.distinct i v k m
        ((c.split.on _ v).symm.trans (n.trans (c.split.on _ m)))
    rw [wall_miss v,LinearMap.zero_apply]
  rfl

theorem graded (z : ∀ i, s i = Packing.sign (γ i)) :
    Skew.Graded (a.family B L).B γ Bool.not := by
  intro i k g
  have y : (wall B L).val (axis F i) (axis F k) ≠ 0 := by
    intro e
    change tightMatrix B.price (wall B L) i k ≠ 0 at g
    simp only [tightMatrix,of_apply,e,ite_self,ne_eq,not_true_eq_false] at g
  have h := (wall_law c.inside i k y).2
  rw [z,z] at h
  cases e : γ i <;> cases f : γ k <;> simp [e,f,Packing.sign] at *

theorem chromatic (z : ∀ i, s i = Packing.sign (γ i))
    (i : Fin n) (h : Partition.ray B j L i ≠ 0) : γ i = γ j := by
  have f : vector j B L i ≠ 0 := by
    intro e
    simp [Partition.ray,Spin.atPrice,e] at h
  have g := (approved c.inside i f).2
  rw [z,z] at g
  cases e : γ i <;> cases y : γ j <;> simp [e,y,Packing.sign] at *

end OpenCard

end NR53.Branched.Rescan.Period
