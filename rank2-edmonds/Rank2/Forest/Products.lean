import Rank2.Forest.Scalar

/-!
# Simultaneous evaluation of all path products in a forest

One level of doubling updates the parent and edge-product registers of all
vertices in parallel. Values on other components are immaterial to correctness
on a given tree. The polynomial height estimate is uniform over all vertices.
-/
set_option autoImplicit false
noncomputable section

namespace Rank2.Forest.Products
open PathCode Internal Code Run

variable {m : ℕ} {K : Type} [Field K] {g : Gauge K}
    {B : Support m} {T : Tree B} {C : Mid m K} {b : Right m K}
    {u : ℕ} {p : Fin m → Fin m} {z : Fin m → K}

def above (p : Fin m → Fin m) : ℕ → Fin m → Fin m
  | 0,i => p i
  | n+1,i => above p n (above p n i)

def accumulated (p : Fin m → Fin m) (z : Fin m → K) : ℕ → Fin m → K
  | 0,i => z i
  | n+1,i => accumulated p z n i * accumulated p z n (above p n i)

structure Labels (T : Tree B) (C : Mid m K) (b : Right m K)
    (p : Fin m → Fin m) (z : Fin m → K) : Prop where
  parent : ∀ i, B i = true → p i = T.parent i
  root : z T.root = 1
  ratio : ∀ i, B i = true → i ≠ T.root → z i = T.ratio C b i

theorem Labels.jump (h : Labels T C b p z) (n : ℕ) {i} (hi : B i = true) :
    above p n i = T.jump n i := by
  induction n generalizing i with
  | zero => exact h.parent i hi
  | succ n ih => rw [above,ih hi,ih (T.jump_stays n hi),Tree.jump]

theorem Labels.telescoping (h : Labels T C b p z) (n : ℕ) {i} (hi : B i = true) :
    T.weight C b i = accumulated p z n i * T.weight C b (T.jump n i) := by
  induction n generalizing i with
  | zero =>
    rw [accumulated,Tree.jump]
    by_cases he : i = T.root
    · rw [he,T.rooted,h.root,one_mul]
    · rw [h.ratio i hi he,T.weight_step C b hi he,mul_comm]
  | succ n ih =>
    rw [accumulated,Tree.jump,h.jump n hi,mul_assoc,← ih (T.jump_stays n hi),← ih hi]

theorem Labels.result (h : Labels T C b p z) (n : ℕ) (hn : m ≤ 2^n) {i} (hi : B i = true) :
    accumulated p z n i = T.weight C b i := by
  have he := h.telescoping n hi
  rw [T.jump_top hi ((T.depth_lt_size hi).le.trans hn),T.weight_root,mul_one] at he
  exact he.symm

abbrev Registers (m : ℕ) := Both (Parent m) (Point m)

def squareAll (m : ℕ) : Code (Registers m) (Registers m) :=
  .pair (.seq .fst (square m))
    (.tab fun i => .mul (.atIdx .snd i) (.read .snd (.atIdx .fst i)))

def fill (m : ℕ) : ℕ → Code (Registers m) (Registers m)
  | 0 => .arg
  | n+1 => .seq (fill m n) (squareAll m)

variable [DecidableEq K]

theorem squareAll_meets (p : Fin m → Fin m) (hz : ∀ i, height g (z i) ≤ u) :
    Meets ((squareAll m).run (height g) (p,z))
      ((fun i => p (p i)),(fun i => z i * z (p i))) (m*13) (u+u+2) := by
  have hs : Meets ((Code.seq Code.fst (square m)).run (height g)
      ((p,z) : Registers m K)) (fun i => p (p i)) (m*5) 0 := by
    simpa [run,Meets,Run.pure] using square_meets (h := height g) p
  have hrow (i : Fin m) :
      Meets ((Code.mul (.atIdx .snd i) (.read .snd (.atIdx .fst i))).run
        (height g) ((p,z) : Registers m K)) (z i * z (p i)) 6 (u+u+2) := by
    have ha : Gives g (.atIdx .snd i) ((p,z) : Registers m K) (z i) 2 u :=
      ⟨by simp [run,atIdx,Meets,Run.pure,step],hz i⟩
    have hb : Gives g (.read .snd (.atIdx .fst i)) ((p,z) : Registers m K) (z (p i)) 3 u :=
      ⟨by simp [run,atIdx,Meets,Run.pure,step],hz _⟩
    exact (ha.mul hb).meets
  have hh := pair_meets hs (Code.tab_meets hrow)
  rw [Fintype.card_fin] at hh
  exact hh.weaken (by omega) (by omega)

omit [DecidableEq K] in
theorem accumulated_height (hz : ∀ i, height g (z i) ≤ u) (p : Fin m → Fin m) (n : ℕ) (i) :
    height g (accumulated p z n i) + 2 ≤ 2^n*(u+2) := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero,one_mul,accumulated]
    exact Nat.add_le_add_right (hz i) _
  | succ n ih =>
    have hi := ih i
    have hj := ih (above p n i)
    rw [accumulated,pow_succ',Nat.mul_assoc]
    have he := height_mul (le_refl (height g (accumulated p z n i)))
      (le_refl (height g (accumulated p z n (above p n i))))
    omega

theorem fill_meets (hz : ∀ i, height g (z i) ≤ u) (p : Fin m → Fin m) (n : ℕ) :
    Meets ((fill m n).run (height g) (p,z))
      (above p n,accumulated p z n) (n*(m*13)) (2^n*(u+2)) := by
  induction n with
  | zero =>
    change Meets (Code.arg.run (A := Registers m) (height g) (p,z)) (p,z)
      (0*(m*13)) (2^0*(u+2))
    simp [Meets,run,Run.pure]
  | succ n ih =>
    have hh (i) : height g (accumulated p z n i) ≤ 2^n*(u+2)-2 :=
      Nat.le_sub_of_add_le (accumulated_height hz p n i)
    have hstep := seq_meets ih (squareAll_meets (above p n) hh)
    rw [fill,Nat.succ_mul,pow_succ',Nat.mul_assoc]
    exact hstep.weaken le_rfl (by
      have := Nat.le_mul_of_pos_left (u+2) (Nat.one_le_pow n 2 (by decide))
      omega)

end Rank2.Forest.Products
