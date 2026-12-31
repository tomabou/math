import Rank2.Reach.Grow

/-! Writes and certified reset of the bit bound after a successful probe. -/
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
variable {Y Z : Matrix (Line m) (Line m) K} {U : Matrix (Line m) Unit K}
    {k : Line m} {f : Line m → Fin m → K}

abbrev State (m : ℕ) := Both (LMat m) (Table (Line m) (Point m))
abbrev Request (d m : ℕ) (J : Type) := Both (Point d) (Both (LMat m) (Mat (Line m) J))
abbrev ReadIn (d m : ℕ) (J : Type) := Both (Request d m J) (State m)

def store (k : T) : Code (Both (State m) (Sample m)) (State m) :=
  .pair (.matrix fun i j => if j=k then .get (.seq .snd .snd) i ()
    else .get (.seq .fst .fst) i j)
    (.tab fun i => if i=k then .seq .snd .fst else .atIdx (.seq .fst .snd) i)

theorem store_ok (hw : Big m w) (hf : Low g h (State m) (Y,f)) (hu : Low g h (Sample m) (y,U))
    (k : T) :
    Cost g (store k) ((Y,f),y,U) (put Y k U,Function.update f k y) (2*w) h := by
  have h₀ := Cost.fst hf (D:=Sample m) (y,U)
  have h₁ := Cost.snd (A:=State m) (Y,f) hu
  refine Cost.weaken (Cost.pair (Cost.matrix (w:=4) (M:=put Y k U) fun i j => ?_)
    (Cost.table (w:=2) (B:=Point m) fun i => ?_)) ?_ (max_le le_rfl le_rfl)
  · rw [put,Matrix.of_apply]
    split
    · exact h₁.right.cell i ()
    · exact h₀.left.cell i j
  · split
    · rename_i he
      subst i; rw [Function.update_self]
      exact h₁.left.weaken (by decide) le_rfl
    · rename_i he
      rw [Function.update_of_ne he]
      exact h₀.right.get i
  · have := area hw (size_line m) (size_line m) (by decide : 4 ≤ 9)
    have := linear hw
    have := size_line m
    omega

def blank (d m : ℕ) (J : Type) : Code (Request d m J) (State m) :=
  .pair (.matrix fun _ _ => .lit false) (.tab fun _ => origin m _)

omit [Fintype J] in
theorem blank_ok (hw : Big m w) (g : Gauge K) (a : Request d m J K) :
    Cost g (blank d m J) a (0,0) (2*w) 2 := by
  refine Cost.weaken (Cost.pair (Cost.matrix (M:=(0 : Matrix T T K)) fun _ _ => Cost.lit g a false)
    (Cost.table fun _ => Cost.table fun _ => Cost.lit g a false)) ?_ (by omega)
  rw [Fintype.card_fin]
  have := area hw (size_line m) (size_line m) (by decide : 1 ≤ 9)
  have hv := Nat.mul_le_mul (size_line m) (size_m m)
  have := size_line m
  have h₁ := thin hw
  have := linear hw
  rw [Nat.mul_add,← Nat.mul_assoc]
  omega

def memoryH (m G h : ℕ) := h+sampleH m G h+2

omit [Fintype J] in
theorem Found.low (he : Found z A B D y U) (hk : Fits kit w G P Q)
    (hz : Stage.Alphabet g h z) (hb : Small g h B) (hd : Small g h D) :
    Low g (memoryH m G h) (Sample m) (y,U) := by
  rcases he with ⟨rfl,rfl,_⟩|⟨hs,hr,⟨j,rfl⟩,_⟩
  · have hh : 2 ≤ memoryH m G h := by unfold memoryH; omega
    exact ⟨fun _ => (height_zero g).trans hh,fun _ _ => (height_zero g).trans hh⟩
  · have hy : Stage.Bounded g h y := by
      intro i
      obtain ⟨l,hl⟩ := hs i
      rw [← hl]; exact hz.2 l
    have hj : Small g h (getR D j) := fun i _ => hd i j
    have hc := sample_ok hk.size hk.solve hb hj hy hr
    exact ⟨fun i => (hy i).trans (by unfold memoryH; omega),
      hc.low.mono (by unfold memoryH; omega)⟩

end Rank2.Reach
