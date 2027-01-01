import LDMI

/-! Regression theorems derived from the public result. No particular
field or weight representation is assumed in the proof cases. -/
open LDMI Finset
open scoped symmDiff
namespace Checks
variable {K W : Type} [Field K] [Field W] [LinearOrder W] [IsStrictOrderedRing W]
  {n x y : ℕ} {z : K → Bool} {hz : ZeroOracle z}

theorem spec {I : Instance n x y K W} {r : Execution (Result n x y)}
    (exec : (solver K W z hz n x y).2.Exec I r) (good : I.Good) : I.Spec r.value := by
  obtain ⟨A,C,rfl,h⟩ := weighted_ldmi
  exact ((h K W z hz n x y I).2.2.2.2 r exec).2.1 good

/- In characteristic two, symmetry and a zero diagonal suffice. -/
omit [Field W] [LinearOrder W] [IsStrictOrderedRing W] in
theorem charTwo {V : Type} (two : (1 : K) + 1 = 0) (M : Mat V K)
    (diag : ∀ i, M i i = 0) (sym : ∀ i j, M i j = M j i) : Alt M := by
  refine ⟨diag, fun i j => ?_⟩
  rw [sym i j,eq_neg_iff_add_eq_zero]
  simpa only [add_mul,one_mul,zero_mul] using congrArg (fun a => a * M j i) two

example (two : (1 : K) + 1 = 0) (I : Instance n x y K W)
    (dl : ∀ i, I.left i i = 0) (sl : ∀ i j, I.left i j = I.left j i)
    (dr : ∀ i, I.right i i = 0) (sr : ∀ i j, I.right i j = I.right j i)
    {r : Execution (Result n x y)} (exec : (solver K W z hz n x y).2.Exec I r) :
    I.Spec r.value :=
  spec exec ⟨charTwo two I.left dl sl, charTwo two I.right dr sr⟩

def fixed (K : Type) [Field K] (P Q : Finset (Fin n)) (L : Finset (Fin x))
    (R : Finset (Fin y)) (w : Fin n → W) : Instance n x y K W :=
  ⟨fun _ _ => 0, P.disjSum L, fun _ _ => 0, Q.disjSum R, w⟩

omit [IsStrictOrderedRing W] in
theorem reg_zero {V : Type} [Fintype V] [DecidableEq V] (s : Finset V) :
    Reg (fun _ _ : V => (0 : K)) s ↔ s = ∅ := by
  constructor
  · intro h
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨_,m⟩ := h.matching ⟨fun _ => rfl,fun _ _ => (neg_zero).symm⟩
    exact m.edge hi rfl
  · rintro rfl; exact reg_empty _

/-- Zero matrices force all witnesses. Disagreeing public twists
force failure, even if each input separately has a feasible solution.
This includes the all-empty success at n = x = y = 0. -/
example (P Q : Finset (Fin n)) (L : Finset (Fin x)) (R : Finset (Fin y))
    (w : Fin n → W) (r : Execution (Result n x y))
    (exec : (solver K W z hz n x y).2.Exec (fixed K P Q L R w) r) :
    r.value = if P = Q then some (P,L,R) else none := by
  have g : (fixed K P Q L R w).Good :=
    ⟨⟨fun _ => rfl,fun _ _ => (neg_zero).symm⟩,⟨fun _ => rfl,fun _ _ => (neg_zero).symm⟩⟩
  have a := spec exec g
  cases hr : r.value with
  | none =>
    rw [hr] at a
    split
    · subst Q
      exact False.elim (a ⟨(P,L,R),by
        simp only [Input.Feasible,fixed,← reg_det,reg_zero,symmDiff_eq_empty,and_self]⟩)
    · rfl
  | some u =>
    rw [hr] at a
    have f := a.1
    simp only [Input.Feasible,fixed,← reg_det,reg_zero,symmDiff_eq_empty,disjSum_inj] at f
    rw [if_pos (f.1.1.symm.trans f.2.1)]
    exact congrArg some (Prod.ext f.1.1 (Prod.ext f.1.2 f.2.2))

abbrev One := Fin 1
abbrev T := Triple One One One
def low : T := (∅,∅,∅)
def high : T := (univ,univ,univ)
def key : One ⊕ One → (One ⊕ₗ One) := toLex

def paired (K : Type) [Field K] (w : W) : Instance 1 1 1 K W :=
  ⟨stair key,∅,stair key,∅,fun _ => w⟩

theorem dichotomy (s : Finset One) : s = ∅ ∨ s = univ := by
  by_cases h : (0 : One) ∈ s
  · right; ext i; rw [Subsingleton.elim i 0]; simp [h]
  · left; ext i; rw [Subsingleton.elim i 0]; simp [h]

omit [Field W] [LinearOrder W] [IsStrictOrderedRing W] in
theorem choices (w : W) (u : T) : (paired K w).Feasible u ↔ u = low ∨ u = high := by
  have inj : Function.Injective key := toLex.injective
  obtain ⟨a,b,c⟩ := u
  rcases dichotomy a with rfl|rfl <;> rcases dichotomy b with rfl|rfl <;>
    rcases dichotomy c with rfl|rfl <;>
    simp [Input.Feasible,paired,← reg_det,reg_stair inj,low,high,One] <;> decide

/-- With a public and a private point on each side, switching the sign
of the single weight changes the optimal public set and both witnesses. -/
example (w : W) (hw : w ≠ 0) (r : Execution (Result 1 1 1))
    (exec : (solver K W z hz 1 1 1).2.Exec (paired K w) r) :
    r.value = some (if 0 < w then high else low) := by
  have a := spec exec (show (paired K w).Good from ⟨alt_stair key,alt_stair key⟩)
  have lo := (choices (K := K) w low).mpr (.inl rfl)
  have hi := (choices (K := K) w high).mpr (.inr rfl)
  have l : (paired K w).value low = 0 := by simp [Input.value,low]
  have h : (paired K w).value high = w := by simp [Input.value,high,paired,One]
  cases e : r.value with
  | none => rw [e] at a; exact False.elim (a ⟨low,lo⟩)
  | some u =>
    rw [e] at a
    rcases (choices w u).mp a.1 with rfl|rfl
    · have b := a.2 _ hi
      rw [l,h] at b
      rw [if_neg (not_lt.mpr b)]
    · have b := a.2 _ lo
      rw [l,h] at b
      rw [if_pos (lt_of_le_of_ne b hw.symm)]

end Checks

/- Execute a tiny case as an additional sanity check. This observation
is not imported by the main theorem. -/
namespace ExampleRun
open LDMI

def emptyInput : Instance 0 0 0 ℚ ℚ :=
  ⟨fun _ _ => 0, ∅, fun _ _ => 0, ∅, fun _ => 0⟩

def inspect (A : Algorithm) {n x y : ℕ} (I : Instance n x y ℚ ℚ) :=
  let z := fun a : ℚ => decide (a = 0)
  let p := (A ℚ ℚ z (fun _ => decide_eq_true_iff) n x y).2
  let r := p.run I
  (r.value, r.time, inputWords ℚ ℚ n x y + r.peak)

#eval inspect solver emptyInput
end ExampleRun
