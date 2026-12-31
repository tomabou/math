import Rank2.OnlineLocal.First
import Rank2.Reach.Detect

/-! A complete search for one obstruction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix (Line m) (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K}
local notation "T" => Line m
open Internal
open Code Elim
variable {G b h n p t r v : ℕ} [DecidableEq K] {g : Gauge K}
  {z : Fin d → K} {P Q : ℕ[X]}
variable {kit : Tools d m} [Fintype J]

def fallback (d m : ℕ) (J : Type) : Code (Question d m J) (Sample m) :=
  .pair (origin _ _) (.matrix fun _ _ => .lit false)

def seek (kit : Tools d m) (J : Type) [Fintype J] [Online.Address J] : Code (Question d m J) (Sample m) :=
  OnlineLocal.First.search (test kit) (trial kit) (fallback d m J)

def Found (z : Fin d → K) (A B : Matrix T T K) (D : Matrix T J K)
    (y : Fin m → K) (U : Matrix T Unit K) :=
  (y = 0 ∧ U = 0 ∧ Silent A B D) ∨
    ((∀ i, y i ∈ Set.range z) ∧ regular B (scales y) ∧
      (∃ j, U = res B (scales y) * getR D j) ∧ A * U ≠ 0)

omit [DecidableEq K] [Fintype J] in
theorem all_silent (hs : ∀ i j, Silent (getL A i) B (getR D j)) : Silent A B D := by
  let f := liftHom m K
  change A.map f * res (B.map f) (scales (vars m K)) * D.map f = 0
  ext i j
  rw [← get_transfer]
  exact congrArg (fun M : Matrix Unit Unit _ => M () ()) (hs i j)

omit [Fintype J] in
theorem fallback_ok (hk : Fits kit w G P Q) (g : Gauge K) (a : Question d m J K) (h : ℕ) :
    Cost g (fallback d m J) a (0,0) (46*w) (testH P Q d m G h) := by
  have ht : Cost g (.matrix fun _ _ => .lit false : Code (Question d m J) (Col m))
      a 0 w 2 := Cost.weaken (Cost.matrix fun _ _ => Cost.lit g a false)
        (area hk.size (size_line m) (size_unit m) (by decide)) le_rfl
  exact ((origin_ok hk.size g a).pair ht).weaken (by omega) (by unfold testH; omega)

def seekW (m w : ℕ) := 93 * dim m^2 * w

theorem seek_ok [Online.Address J] (hk : Fits kit w G P Q) (hz : Stage.Alphabet g h z)
    (ha : Small g h A) (hb : Small g h B) (hd : Small g h D)
    (hj : Fintype.card J ≤ dim m) :
    ∃ y U, Cost g (seek kit J) (z,A,B,D) (y,U) (seekW m w) (testH P Q d m G h) ∧
      Found z A B D y U := by
  choose y h₁ h₂ h₃ h₄ h₅ using probe hk hz ha hb hd
  obtain ⟨⟨x,U⟩,he,hh⟩ := OnlineLocal.First.select h₅ (fun i _ => h₄ i)
    (fallback_ok hk g (z,A,B,D) h)
  refine ⟨x,Matrix.of U,he.weaken ?_ le_rfl,?_⟩
  · have hv : Fintype.card (Place m J) ≤ dim m ^ 2 := by
      unfold Place; rw [Fintype.card_prod,sq]; exact Nat.mul_le_mul (size_line m) hj
    have ht := Nat.mul_le_mul hv (show 46*w+1 ≤ 47*w by have := large hk.size; omega)
    have hw := Nat.le_mul_of_pos_left w (Nat.pow_pos (size_pos m) (n:=2))
    unfold seekW
    ring_nf at ht hw ⊢
    omega
  · rcases hh with ⟨i,hi,ht⟩|⟨hn,ht⟩
    · have ht' : x = y i ∧ U = res B (scales (y i))*getR D i.2 := Prod.mk.inj ht
      obtain ⟨rfl,rfl⟩ := ht'
      refine Or.inr ⟨h₁ i,h₂ i,⟨i.2,rfl⟩,fun H => ?_⟩
      exact of_decide_eq_true hi (congrArg (fun M : Matrix T Unit K => M i.1 ()) H)
    · simp only [Prod.mk.injEq] at ht
      refine Or.inl ⟨ht.1,ht.2,all_silent ?_⟩
      intro p q
      apply silent_at_max (h₃ (p,q)) (h₂ (p,q))
      ext ⟨⟩ ⟨⟩
      rw [Matrix.mul_assoc]
      have hne := hn (p,q)
      by_contra hh
      exact hne (decide_eq_true hh)

end Rank2.Reach
