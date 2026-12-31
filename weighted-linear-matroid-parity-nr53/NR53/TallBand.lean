import NR53.ThirdFast
import NR53.SoloService
import NR53.MenuCost

/-! The part of the short-block interface that still needs a tower
has an odd distance at least five. The other cases already have implementations. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Route
section
open Finset
variable {F : Type} [Field F] [DecidableEq F] {a : State F}
    {d b k : ℕ} {s : ℝ} {I : Type*}

structure Deeper (a : State F) (d : ℕ) : Prop extends Short a d where
  five : 5 ≤ d
  odd : 2*(d/2)+1 = d

omit [DecidableEq F] in
theorem Short.deeper (h : Short a d) (no : d ≠ 3) : Deeper a d := by
  obtain ⟨_,_,g,t⟩ := h.hit
  have := (g.length h.valid).1
  have := h.three
  exact ⟨h,by omega,by omega⟩

structure Higher (F : Type) [Field F] where
  run : State F → ℕ → ℕ × Answer
  correct : ∀ a d, Deeper a d → Filled a d (run a d)

def Higher.install (z : Higher F) : Group F where
  run a d := if d = 3 then Third.block a else z.run a d
  ok a d h := by
    split
    next e => subst d;exact Third.filled h
    next n => exact z.correct a d (h.deeper n)

abbrev DeepCase (F : Type) [Field F] := {i : State F × ℕ // Deeper i.1 i.2}

def Higher.Fits (z : Higher F) (s : ℝ) :=
  Paid F (fun i : DeepCase F => (entry i.val.1,i.val.2))
    (fun i => z.run i.val.1 i.val.2)
    (fun i => (scale i.val.1 i.val.2:ℝ)*oneRate s i.val.1.1)

theorem Higher.Fits.menu {δ : ℝ} {z : Higher F} (w : z.Fits (2+δ)) (hδ : 0 < δ) :
    MenuCost (2+δ) (oneRate (2+δ)) (HI.first F) z.install := by
  have u := unit_charged F hδ
  refine ⟨u.square,u.thin,u.power,u.cover,?_,?_⟩
  · exact (HI.paid_first (fun i : Entry F => i.val)
      (fun i => i.property.1) (fun i => i.property.2)).mono fun _ =>
      le_add_of_nonneg_left (by unfold Greedy.rate wideTime; positivity)
  · let x := fun i : SmallCase F => (entry i.val.1,i.val.2)
    let T := fun i : SmallCase F => (scale i.val.1 i.val.2:ℝ) * oneRate (2+δ) i.val.1.1
    have h : Budget T := fun i => one_le_mul_of_one_le_of_one_le
      (show 1 ≤ (scale i.val.1 i.val.2:ℝ) by exact_mod_cast size_pos _ _)
      (((show (1:ℝ) ≤ i.val.1.1.rows by exact_mod_cast i.property.pos).trans
        (Greedy.rate_at_least i.property.pos u.power)).trans (u.cover _ i.property.pos))
    have e := (Fixed.right.eq (.num 3)).paid (F := F) x h
    apply Paid.test (p := fun i => i.val.2 = 3) h e
    · let J := {i : SmallCase F // i.val.2 = 3}
      have g (i : J) : Short i.val.val.1 3 := by
        have q := i.val.property;rw [i.property] at q;exact q
      have q := Third.paid_block u.thin u.power (fun i : J => i.val.val.1) g
      have l (i : J) : (scale i.val.val.1 3:ℝ)*Greedy.rate (2+δ) i.val.val.1.1 ≤ T i := by
        unfold T
        rw [i.property]
        exact mul_le_mul_of_nonneg_left (u.cover _ i.val.property.pos) (by positivity)
      apply (Paid.input.fst.seq (q.mono l)).congr
      intro i;simp [Higher.install,i.property]
    · let J := {i : SmallCase F // ¬i.val.2 = 3}
      let g := fun i : J => (⟨i.val.val,i.val.property.deeper i.property⟩ : DeepCase F)
      apply (Paid.pull w g).congr
      intro i;simp [Higher.install,i.property,g]

end

/-! Allow any batch width satisfying the two geometric constraints. The width and the cost bound are separate from the witness for a shortest exchange. -/
section
open Finset Len
variable {F : Type} [Field F] [DecidableEq F] {a : State F}
    {d b k : ℕ} {s : ℝ} {I : Type*}

structure Tall (a : State F) (d : ℕ) : Prop where
  valid : Valid a
  pos : 0 < a.1.rows
  low : Floor a d
  hit : Hit a d
  five : 5 ≤ d
  odd : 2*(d/2)+1 = d
  square : (d/2+1)^2 ≤ a.1.rows

structure Room (a : State F) (d b : ℕ) : Prop where
  pos : 0 < b
  fit : (d/2+1)*(b*b) ≤ a.1.rows

structure Tower (F : Type) [Field F] where
  val : State F × ℕ
  width : ℕ
  property : Tall val.1 val.2
  room : Room val.1 val.2 width

def Attained (a : State F) (d b : ℕ) (y : ℕ × Answer) :=
  Window a.1.matrix (pairsAt a.1 a.2) (unitsAt a.1 a.2) (pairsAt a.1 y.2)
    (unitsAt a.1 y.2) d y.1 ∧ y.1 ≤ b ^ 2 ∧
    (b ^ 2 ≤ y.1 ∨ Floor (a.1,y.2) (d+1))

omit [DecidableEq F] in
theorem Deeper.cubic (h : Deeper a d) : (d/2+1)^3 ≤ a.1.rows := by
  have p := h.five
  have sz := h.many
  have small : d ≤ cubefloor a.1.rows := by
    by_contra! l
    rw [scale,Ordinary.size,Nat.div_eq_of_lt l] at sz
    omega
  exact (Nat.pow_le_pow_left (show d/2+1 ≤ cubefloor a.1.rows by omega) 3).trans
    (cubic_le _)

omit [DecidableEq F] in
theorem Deeper.tall (h : Deeper a d) : Tall a d :=
  ⟨h.valid,h.pos,h.low,h.hit,h.five,h.odd,
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)).trans h.cubic⟩

omit [DecidableEq F] in
theorem Deeper.room (h : Deeper a d) : Room a d (scale a d) := by
  have p : 0 < scale a d := size_pos _ _
  have five := h.five
  have w := (dimensions (M := a.1.rows) (d := d) (by omega) h.many).2.2.2.1
  rw [pow_two] at w
  exact ⟨p,(Nat.mul_le_mul_right _ (show d/2+1 ≤ d by omega)).trans w⟩

def ascend (i : DeepCase F) : Tower F :=
  ⟨i.val,scale i.val.1 i.val.2,i.property.tall,i.property.room⟩

end

end NR53.Ordinary.Route
