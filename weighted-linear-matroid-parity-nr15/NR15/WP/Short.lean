import NR15.WP.Clerk
import NR15.DP.WakePivot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}

def Short (R : Finset ℕ) (a : Col F) (k : ℕ) :=
  ∀ j ∈ R, k ≤ j → a j = 0

theorem Short.up (v : Short R a i) (w : i ≤ j) : Short R a j :=
  fun k hk t => v k hk (w.trans t)

theorem Short.sub (v : Short R a i) (w : Short R b i) (t : F) :
    Short R (a - t • b) i :=
  fun k hk e => by simp [v k hk e,w k hk e]

theorem Short.index (v : Short R a i) (w : j ∈ R) (e : a j ≠ 0) : j < i :=
  lt_of_not_ge fun l => e (v _ w l)

theorem short_old (g : DP.Open R V A) (hi : i ∈ V) : Short R (A i) i :=
  g.dag _ hi

theorem short_drop (w : Fork R V a b i) : Short R b i := by
  intro k hk s
  rcases s.eq_or_lt with rfl|v
  · exact w.right
  exact (w.ends k hk v).2

/-- A position may itself be late. It suffices for its column to be
supported strictly before the inserted pivot. -/
theorem short_pivot (e : Fork R V a b i) (g : DP.Open R V A)
    (h : Best R (Pair V A (A i) b) P)
    (u : Wake s R V A a b (insert i P) k) (v : Short R (A k) i) (l : k ∈ V) (z₀ : Heads V s) (eq : s k = k) :
    Wake s R V A (A i) b P k := by
  have q := e.ends.best g.dag e.transit e.row e.left e.right h
  have z := h.ok.below g.dag h.sub (e.ends.lower g.dag e.transit e.right)
  cases u with
  | source _ _ hv => exact False.elim (hv l)
  | @next j r x hj hv np ns p w =>
    have ne : j ≠ i := fun t => hj.row.2 (mem_insert.mpr (.inl t))
    have ji : j < i := by
      apply lt_of_not_ge
      intro wj
      have s := e.ends.zero g.dag q.sub q.ok hj.row.1 (lt_of_le_of_ne wj ne.symm) p
      apply w
      rw [act,v _ hj.row.1 wj,s.left,sub_self]
    refine .next (hj.pivot e.ends g.dag e.row e.transit e.right z q ji)
      hv (fun t => np (mem_insert_of_mem t)) ns (p.pivot g.dag e.row e.transit e.right z) ?_
    rwa [act,read_insert z.notMem,v _ e.row le_rfl,mul_zero,zero_add] at w
  | copy _ _ _ _ _ _ mv lt id _ _ =>
    exact False.elim (lt.not_ge ((id.trans eq).symm.le.trans (z₀.low _ mv)))

def Award (R V : Finset ℕ) (A : Columns F) (s : ℕ → ℕ) (χ : ℕ → Bool)
    (T : Caps) (k : ℕ) (a b : Col F) :=
  ∀ {P}, Best R (Pair V A a b) P → ∀ j ∈ leaders V s,
    Short R (A j) k → (¬Wake s R V A a b P j) → j ∈ T (χ j)

theorem Award.smaller (h : Award R V A s χ T k a b) (e : i ≤ k) :
    Award R V A s χ T i a b :=
  fun w j hj u => h w j hj (u.up e)

theorem Award.swap (h : Award R V A s χ T k a b) :
    Award R V A s χ T k b a :=
  fun w j hj u v => h w.swap j hj u fun y => v (y.map fun _ _ _ p => p.swap)

theorem Award.sub (h : Award R V A s χ T k a b) (t : F) :
    Award R V A s χ T k a (b - t • a) :=
  fun w j hj u v => h w.unsub j hj u fun y => v (y.map fun _ _ _ p => p.sub t)

theorem Award.pivot (h : Award R V A s χ T k a b) (g : DP.Open R V A)
    (z : Heads V s) (e : Fork R V a b i) (lt : i ≤ k) :
    Award R V A s χ T i (A i) b := by
  intro P w j hj u v
  exact h (e.ends.best g.dag e.transit e.row e.left e.right w) j hj
    (u.up lt) fun y => v (short_pivot e g w y u (z.leaders_iff.mp hj).1 z (z.leaders_iff.mp hj).2)

end NR15.WP
