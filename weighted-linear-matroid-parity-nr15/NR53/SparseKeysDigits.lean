import NR53.HeavyGroupExact
import NR53.NeedleIndices

/-! Each pass sorts just one binary digit by stable counting, carrying the inverse permutation. -/
set_option autoImplicit false
noncomputable section
namespace NR53.SparseKeys
open Finset Heavy.Group

section
variable {n m i j k l r t : ℕ}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

abbrev Series := ℕ × Mem ℕ
abbrev Packet := ℕ × Series
abbrev Frame := ℕ × Mem ℕ
variable {x : Series} {y : Packet}

def bitList (x : Series) (b : ℕ) :=
  tab 0 x.1 fun j => x.2 j / b % 2

def start (x : Series) : Frame := (1,tab 0 x.1 id)

def step (x : Series) (a : Frame) : Frame :=
  (a.1*2,weave x.1 1 a.2 (bitList x a.1))

def passes (x : Series) : ℕ → Frame
  | 0 => start x
  | k+1 => step x (passes x k)

theorem digit_le (x : Series) (b : ℕ) :
    ∀ i < x.1, bitList x b i ≤ 1 := by
  intro i h
  rw [bitList,tab_in _ _ h]
  omega

theorem frame_shape (x : Series) (k : ℕ) :
    (passes x k).1 = 2^k ∧ Permutes x.1 (passes x k).2 := by
  induction k with
  | zero =>
    refine ⟨rfl,?_,?_⟩
    · intro i j e
      change tab 0 x.1 id i.val = tab 0 x.1 id j.val at e
      rw [tab_in _ _ i.isLt,tab_in _ _ j.isLt] at e
      exact Fin.ext e
    intro i e
    change tab 0 x.1 id i < x.1
    rw [tab_in _ _ e]
    exact e
  | succ k ih =>
    rw [passes]
    exact ⟨by simp only [step,ih.1,pow_succ],weave_perm ih.2 (digit_le x _)⟩

theorem digit_order {u v b : ℕ} (l : u % (b*2) < v % (b*2)) :
    u/b%2 < v/b%2 ∨ u/b%2 = v/b%2 ∧ u%b < v%b := by
  have q : u/b%2 ≤ v/b%2 := by
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self v b 2]
    exact Nat.div_le_div_right l.le
  rcases q.eq_or_lt with e|e
  · rw [Nat.mod_mul,Nat.mod_mul (x:=v),e] at l
    exact Or.inr ⟨e,by omega⟩
  exact Or.inl e

end

/-! The final permutation orders all in-range keys. The bound restricts indices only and does not depend on the field. -/
section
variable {n m i j k l r t : ℕ} {x : Series} {y : Packet}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

theorem passes_order (hi : i < x.1) (hj : j < x.1) (k : ℕ)
    (h : x.2 i % 2^k < x.2 j % 2^k) :
    (passes x k).2 i < (passes x k).2 j := by
  induction k with
  | zero => simp at h;omega
  | succ k ih =>
    rw [pow_succ] at h
    rw [passes]
    have y := frame_shape x k
    refine weave_before y.2 (digit_le x _) hi hj ?_
    rw [bitList,tab_in _ _ hi,tab_in _ _ hj,y.1]
    exact (digit_order h).imp_right fun v => ⟨v.1,ih v.2⟩

def depth (m : ℕ) := logFactor m + 1
def ranks (y : Packet) := (passes y.2 (depth y.1)).2
def ordered (y : Packet) : Series := (y.2.1,keys y.2.1 (ranks y) y.2.2)
def Bounded (m : ℕ) (x : Series) := ∀ i < x.1, x.2 i < m

theorem rank_perm (y : Packet) : Permutes y.2.1 (ranks y) := (frame_shape ..).2

theorem ordered_at (h : i < y.2.1) :
    (ordered y).2 (ranks y i) = y.2.2 i := keys_at (rank_perm y) _ h

theorem rank_before (u : Bounded y.1 y.2) (hi : i < y.2.1) (hj : j < y.2.1)
    (l : y.2.2 i < y.2.2 j) : ranks y i < ranks y j := by
  have q : y.1 < 2^depth y.1 :=
    (show y.1 < y.1+2 by omega).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (y.1+2))
  apply passes_order hi hj
  rw [Nat.mod_eq_of_lt ((u _ hi).trans q),Nat.mod_eq_of_lt ((u _ hj).trans q)]
  exact l

theorem rank_onto (y : Packet) (h : j < y.2.1) :
    ∃ i < y.2.1, ranks y i = j := by
  let p := fun i : Fin y.2.1 => (⟨ranks y i.val,(rank_perm y).2 _ i.isLt⟩ : Fin y.2.1)
  have g : Function.Injective p := fun _ _ e => (rank_perm y).1 (congrArg Fin.val e)
  obtain ⟨i,e⟩ := Finite.surjective_of_injective g ⟨j,h⟩
  exact ⟨_,i.isLt,congrArg Fin.val e⟩

end

end NR53.SparseKeys
