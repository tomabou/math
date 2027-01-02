import NR53.RepairLanding
import NR53.RepairDot
import NR53.RepairSpent
import NR53.PulseBudget
import NR53.EchoCache
import NR53.SkipClock
import NR53.SplitCost
import NR53.EventsPort
import NR53.SplitCosted
import NR53.RepairRestore

/-! Two trial blocks of width a encode every entry of the unmasked output, even when the opening operation has replaced within-part entries in the working table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair
section
open Matrix Finset Skew Skew.Hubs Front Wedge Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K M D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}

section
variable {a b : ℕ} {r : Fin a → Fin n}
  {L R : Matrix (Fin n) (Fin a) F}

/-! Actual readout of selected rows of the full repaired table. The number of probes is twice the row count of the old small side. The decoder does not touch a dense square array. -/
section
variable {X : Type} {J : Type*} {T : J → ℝ}

abbrev OutSpec := (ℕ × ℕ × ℕ) × Mem ℕ

end

end

/-! The exact allowance of every old leaf follows from the cached walk. Between events the allowance grows only after its old entry time. -/
theorem Frame.step_spent (r : Frame d P α K x A z t D) (h : Separated d P K)
    (m : Timed d P α x) (w : Look A z P₀) (i : Fin n) :
    Spent i z (hopBack z) (max 0 (t+elapsed z-d i) - max 0 (t-d i)) := by
  by_cases b : t < d i
  · have v := r.contacts.isolated (r.isolated h m)
    have a : Whole (startHubs A z.1.1) d t := r.linked.whole
    have q := quiet_spent w ((actual_tight B z.1.1 r.price).dark a v w.guide b)
    unfold Spent at q ⊢; omega
  · have q := tick_spent w i
    unfold Spent at q ⊢; omega

theorem spent_walk (j : Walk A z P₀ z') (r : Frame d P α K x A z t D)
    (h : Separated d P K) (m : Timed d P α x) (i : Fin n) :
    Spent i z z' (max 0 (t+leftTime z-d i) - max 0 (t-d i)) := by
  induction j generalizing t D with
  | stop _ e => simp [Spent,e]
  | @step U H _ B A z y P₀ w _ ih =>
    have q := (r.step_spent h m w i).trans (ih (r.step h m w))
    have u : t+(elapsed z:ℤ)+leftTime (hopBack z) = t+leftTime z := by
      rw [Look.spent];have := w.le;omega
    rw [u] at q
    unfold Spent at q ⊢;omega

theorem Launch.spent (v : Launch s P d K f D A z P₀)
    (h : Joined s P d times color f K) (j : Walk A z P₀ z') (i : Fin n) :
    Spent i z z' ((leftTime z:ℤ)-d i) := by
  have q := spent_walk j v.frame h.separated h.initial i
  have := v.limit i
  have := h.nonneg i
  unfold Spent at q ⊢; omega

/-! From the same walk, obtain the exact requested entries of the repaired table as well as the price transfer and physical path bounds. Row requests may be arbitrary or repeated. -/
section
variable {a b : ℕ} {r : Fin a → Fin n}
  {L R : Matrix (Fin n) (Fin a) F}
variable {X : Type} {J : Type*} {T : J → ℝ}

/-! Make trial rows from only the small side of the child table in its current coordinates. The program neither receives nor computes the dense child change of basis. -/
section

abbrev Sheet (F : Type) := Mem ℕ × Grid F

variable {spec : OutSpec} {sheet : Sheet F}

end

/-! Entry factors are supplied in the current frame. Pulling them back by the child transformation is only a proof step. The execution sees the actual rows of the table. -/
section
variable {spec : OutSpec} {sheet : Sheet F}

theorem Joined.alt (h : Joined s P d times color f K) : Alt K :=
  Wedge.alt_of_entries (fun i => by by_contra e;exact h.bipartite i i e rfl)
    (fun i j => h.skew j i)

/-! Store only external contacts of the current parts in the search data. Splitting and trial transformations need the old part structure, which this operation leaves unchanged. -/
section
variable {W : Type} {g : Fin n → W} {c : Fin n → Bool} {i j : Fin n}
  {β : Mem F}

def mask (A : Hubs B H) (K : Matrix (Fin n) (Fin n) F) :=
  Matrix.of fun i j => if A.ofAxis i = A.ofAxis j then 0 else K i j

theorem mask_alt (A : Hubs B H) (e : Alt K) : Alt (mask A K) := by
  apply Wedge.alt_of_entries
  · intro i; simp [mask]
  · intro i j
    by_cases y : A.ofAxis i = A.ofAxis j
    · simp [mask,y]
    · simp [mask,y,Ne.symm y,e.entry i j]

def maskedFamily (A : Hubs B H) (e : Alt K) (x : Fin n → F) : Family F (Fin n) U :=
  { B with B := mask A K, c := x, form := mask_alt A e }

def maskedHubs (A : Hubs B H) (e : Alt K) (x : Fin n → F) :
    Hubs (maskedFamily A e x) H :=
  ⟨A.ofAxis,A.hub,A.tip,A.own,A.diff,A.cover,A.exists_tip,A.direction⟩

theorem mask_support {i j : Fin n} (m : mask A K i j ≠ 0) :
    A.ofAxis i ≠ A.ofAxis j ∧ K i j ≠ 0 := by
  rw [mask,Matrix.of_apply] at m
  split at m
  · exact (m rfl).elim
  next q => exact ⟨q,m⟩

theorem mask_clean (A : Hubs B H) (e : Alt K) (x : Fin n → F) :
    NoInside (maskedHubs A e x) (mask A K) := by
  intro i j h
  exact ite_eq_left (show A.ofAxis i = A.ofAxis j from h)

theorem pin_eq (A : Hubs B H) (i j : Fin n) :
    (Wedge.home A i).val = (Wedge.home A j).val ↔ A.ofAxis i = A.ofAxis j := by
  constructor
  · intro h
    have m := congrArg A.ofAxis (Fin.ext h : Wedge.home A i = Wedge.home A j)
    simpa [Wedge.home,A.own] using m
  · intro h;rw [Wedge.home,Wedge.home,h]

end

end

end

end

/-! Full R.5, including two distinct old children that begin at exactly the same time. Their mutual contact is given by the untransformed entry at that instant. -/
section
open Matrix Finset Skew
variable {F I J U : Type} [Field F] [Fintype I] [DecidableEq I]
  {P Q R : I → ℤ} {D G K M : Matrix I I F} {x y : I → F} {i j : I} {a b : ℤ}
variable [Fintype U] {s : I} {d : I → ℤ} {t : U → ℤ} {f : U → I → F} {color : I → Bool}
variable {g : I → J} {δ : J → ℤ}
variable (r : Formation g s P d t color f K)

include r

theorem Formation.alongside (n : g i ≠ g j) (e : d i = d j)
    (h : K i j ≠ 0) : 0 ≤ P i + P j := by
  have u := r.pair i j n
  dsimp only at u
  rw [max_eq_right e.le,r.rows.simultaneous K e] at u
  have v := u h
  have := r.first
  unfold outerPrices at v
  split_ifs at v <;> subst_vars <;> omega

theorem Formation.all_children (n : g i ≠ g j)
    (h : adjusted s d K f i j ≠ 0) : |d i-d j| ≤ P i+P j := by
  by_cases e : d i = d j
  · rw [e,sub_self,abs_zero]
    by_cases v : K i j = 0
    · apply r.joined.inner i j e
      intro b
      exact h (by rw [adjusted,Matrix.sub_apply,v,b,sub_self])
    · exact r.alongside n e v
  · exact r.joined.separated i j e h

theorem Formation.carried (l : Internal g D) (v : Carries P Q D) (n : g i ≠ g j)
    (h : transport D (adjusted s d K f) i j ≠ 0) : |d i-d j| ≤ Q i + Q j := by
  obtain ⟨k,a,y,z,u⟩ := transport_trace h
  have e := l i k y
  have w := l j a z
  rw [r.together i k e,r.together j a w]
  exact (r.all_children (by rwa [← e,← w]) u).trans (add_le_add (v i k y) (v j a z))

theorem Formation.start (l : Internal g D) (v : Carries P Q D) :
    Timed d Q (P s) (D *ᵥ center s f) := by
  intro i y
  obtain ⟨k,a,b⟩ := vec_trace y
  rw [r.together i k (l i k a)]
  exact (r.joined.initial _ b).trans (v i k a)

end

/-! A side-compatible child transformation sends both the original table and the adjusted table to alternating bipartite tables. In particular, the two extra columns have opposite colors. -/
section
open Matrix Finset Skew Skew.Hubs Front Wedge Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K M D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
variable {a b : ℕ} {r : Fin a → Fin n}
  {L R : Matrix (Fin n) (Fin a) F}
variable {X : Type} {J : Type*} {T : J → ℝ}
variable {spec : OutSpec} {sheet : Sheet F}
variable {W : Type} {g : Fin n → W} {c : Fin n → Bool} {i j : Fin n}
  {β : Mem F}

def Preserves (D : Matrix (Fin n) (Fin n) F) (color c : Fin n → Bool) :=
  ∀ i j, D i j ≠ 0 → c i = color j

theorem Preserves.mono (h : Preserves D color c) {b : Bool} (v : MonoRow color b x) :
    MonoRow c b (D *ᵥ x) := by
  intro i y
  obtain ⟨j,e,m⟩ := vec_trace y
  exact (h i j e).trans (v j m)

theorem Preserves.cross (h : Preserves D color c) (v : ∀ i j, K i j ≠ 0 → color i ≠ color j) :
    Graded (transport D K) c Bool.not := by
  intro i j y
  obtain ⟨u,w,e,f,m⟩ := transport_trace y
  rw [h i u e,h j w f]
  have r := v u w m
  cases h₁ : color u <;> cases h₂ : color w <;> simp_all

theorem Joined.active (h : Joined s P d times color f K) :
    Alt (adjusted s d K f) := by
  intro x
  rw [adjusted,Matrix.sub_mulVec,dotProduct_sub,h.alt x,biv_alt _ _ x,sub_self]

theorem Joined.cross (h : Joined s P d times color f K) :
    ∀ i j, adjusted s d K f i j ≠ 0 → color i ≠ color j := by
  intro i j e u
  apply e
  have m (a b : Fin n) (v : color a = color b) : center s f a * lateRow s d K b = 0 := by
    by_contra r
    exact (h.beta (right_ne_zero_of_mul r)).1
      (v.symm.trans (h.column (left_ne_zero_of_mul r)).1)
  have z : K i j = 0 := by by_contra q;exact h.bipartite _ _ q u
  rw [adjusted,Matrix.sub_apply,biv,Matrix.sub_apply,Matrix.vecMulVec_apply,
    Matrix.vecMulVec_apply,m i j u,mul_comm,m j i u.symm,z,sub_self,sub_self]

/-! Form the adjusted working rectangle before the local move. The two right-hand sides are already expressed in child coordinates. A single equality of stored pivot indices tests common membership. -/
section
variable {y : Data F} {w : Fin n → F}

structure Chart (A : Hubs B H) (y : Data F) (M : Matrix (Fin n) (Fin n) F)
    (x : Fin n → F) : Prop where
  width : y.1.1 = n
  small : y.1.2 ≤ n
  hubs : ∀ i : Fin n, y.2.1 i.val = (Wedge.home A i).val
  rows : ∀ i j : Fin n, i.val < y.1.2 → y.2.2.1 i.val j.val = M i j
  start : ∀ i : Fin n, y.2.2.2 i.val = x i

end

/-! Preconditions on repaired children and the old chain, before a movement has started. There is no assumption on the adjusted table, on a resolution or on an output. -/
section

def printed (z : Cabinet F) : Data F := z.1.1.1.1

def shade (n : ℕ) (z : Cabinet F) := side (small n (printed z).1.2)

structure Children (g : Fin n → W) (s : Fin n) (P d : Fin n → ℤ)
    (color : Fin n → Bool) (K : Matrix (Fin n) (Fin n) F)
    (f : V → Fin n → F) (D : Matrix (Fin n) (Fin n) F)
    (A : Hubs B H) (P₀ : H → FamilyOut F (Fin n)) (z : Cabinet F) (β : Mem F) : Prop where
  table : Chart A (printed z) (transport D K) (D *ᵥ center s f)
  beta : ∀ i : Fin n, β i.val = (D *ᵥ lateRow s d K) i
  palette : Preserves D color (shade n z)
  shelf : Loaded A (Front.paint n z.1.1) (evalAt n z.1.1.1.2) (piles n z) P₀
  parity : ∀ i : Fin n, tint (z.1.1.1.2 (Wedge.home A i).val) = tint (z.1.1.1.2 i.val)
  sub : ∀ i j, A.ofAxis i = A.ofAxis j → g i = g j
  inside : ∀ i j : Fin n, A.ofAxis i ≠ A.ofAxis j → g i = g j → transport D K i j ≠ 0 →
    0 ≤ z.1.1.1.2 i.val + z.1.1.1.2 j.val
  split : Internal g D
  price : Carries P (evalAt n z.1.1.1.2) D
  unit : IsUnit D
  start : z.1.1.2.1 = -P s
  limit : ∀ i, d i ≤ (leftTime z : ℤ)

variable (r₀ : Formation g s P d times color f K)
  (u : Children g s P d color K f D A P₀ z β)

end

end

end NR53.Repair
