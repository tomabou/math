import WLMI.BodyHeight.Bounds
import WLMI.Pairs.RepairCost
import WLMI.Weights.Quantile

/-! # The actual price scale, counting loop and natural literal builders -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits

variable {K X : Type} [Field K] [DecidableEq K]

def powTree : ℕ → Twin.Tree
  | 0 => .atom .one
  | k+1 => .seq (powTree k) (.seq (.pair (.atom .copy) (.atom .copy)) (.atom .add))

theorem pow_tree (k : ℕ) : tree (Flag.powerOfTwo (K:=K) (X:=X) k).program = powTree k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [powTree,←ih]
    rfl

theorem nat_tree (k : ℕ) :
    tree (Model.Build.natural (K:=K) (X:=X) k).program =
      .seq (.atom (.index (k+1) k)) (.atom (.val (k+1))) := by rfl

def countTree (k : ℕ) : Twin.Tree :=
  .fold k (.atom .zero)
    (.seq (.pair (.atom .one) (.seq (.atom .snd) (.atom .snd))) (.atom .add))

theorem count_tree (k : ℕ) : tree (Ball.indexCost (K:=K) (X:=X) k).program = countTree k := by
  rfl


variable {n u : ℕ} {w : Fin n → ℚ} {v : V} {l : List Event} {S T : V → Prop}

theorem pass.prepend (h : pass S T l v) (t : List Event) : pass S T (t ++ l) v := by
  induction t with
  | nil => exact h
  | cons _ _ ih => exact Or.inl ih

theorem pass.append (h : pass S T l v) (t : List Event) : pass S T (l ++ t) v := by
  induction l generalizing v with
  | nil => exact pass.input h
  | cons e es ih =>
    rw [pass] at h
    rw [List.cons_append,pass]
    rcases h with h|⟨ha,hc,hh⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨ha.mono (fun _ ht => ih ht),hc,hh⟩

abbrev First (w : Fin n → ℚ) (u : ℕ) (l : List Event) := Level w u l 1

theorem First.ext (h : First w u l v) (t : List Event) : First w u (l ++ t) v := by
  simp only [First,Level,List.reverse_append] at h ⊢
  exact h.prepend _

theorem First.embed (h : First w u l v) (a b : List Event) :
    First w u (a ++ l ++ b) v := by
  apply First.ext
  simp only [First,Level,List.reverse_append] at h ⊢
  exact h.append _

theorem First.add {x y : ℝ} (h : First w u l (.real x)) (g : First w u l (.real y)) :
    First w u (l ++ [(.add,.prod (.real x) (.real y))]) (.real (x+y)) := by
  simp only [First,Level,List.reverse_append,List.reverse_singleton,List.singleton_append,pass]
  exact Or.inr ⟨.prod (.real h) (.real g),trivial,.here⟩

theorem events_bind {A B : Type} (j : Journal A) (f : A → Journal B) :
    (j.bind f).events = j.events ++ (f j.erase.eval.1).events := by
  induction j with
  | done => rfl
  | tick e g ih =>
    cases e <;> simp only [Journal.bind,Journal.events,Journal.erase,Model.Log.eval,
      Model.addCost,ih,List.cons_append]

theorem result_bind {A B : Type} (j : Journal A) (f : A → Journal B) :
    (j.bind f).erase.eval.1 = (f j.erase.eval.1).erase.eval.1 := by
  induction j with
  | done => rfl
  | tick _ _ ih => exact ih ()

theorem power (x : V) (k : ℕ) :
    (observe (powTree k) x).erase.eval.1 = .real ((2:ℝ)^k) ∧
    First w u (observe (powTree k) x).events (.real ((2:ℝ)^k)) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨rfl,Level.seed .one⟩
  | succ k ih =>
    rw [powTree,observe,result_bind,events_bind,ih.1,pow_succ,mul_two]
    refine ⟨rfl,?_⟩
    let z : V := .real ((2:ℝ)^k)
    let l : List Event := [(.copy,z),(.copy,z)]
    have h := ih.2.ext l
    have hh := h.add h
    rw [List.append_assoc] at hh
    exact hh

/-- The actual repeated doubling builder supplies a first-pass operand,
even if its input value is unrelated to the arithmetic. -/
theorem scale (x : V) (k : ℕ) (a b : List Event) :
    First w u (a ++ (observe (tree (Flag.powerOfTwo (K:=K) (X:=X) k).program) x).events ++ b)
      (.real ((2:ℝ)^k)) := by
  rw [pow_tree]
  exact (power x k).2.embed a b

def countStep (x : V) (i : Fin n) (y : V) : Journal V :=
  observe (.seq (.pair (.atom .one) (.seq (.atom .snd) (.atom .snd))) (.atom .add))
    (.prod x (.prod (.nat i.val) y))

theorem countdown {N : ℕ} (x : V) (m : ℕ) (hm : m ≤ N) (q : ℝ) (h : First w u l (.real q)) :
    First w u (l ++ (Journal.countdown (n:=N) (countStep x) m hm (.real q)).events)
      (.real (q + m)) := by
  induction m generalizing q l with
  | zero =>
    rw [Nat.cast_zero,add_zero]
    change First _ _ (l ++ []) _
    rwa [List.append_nil]
  | succ m ih =>
    let z : V := .prod (.nat m) (.real q)
    let t : List Event := [(.one,.prod x z),(.snd,.prod x z),(.snd,z)]
    have h' := h.ext t
    have ha : First w u (l ++ t) (.real 1) := Level.seed .one
    have hh := ih (Nat.le_of_succ_le hm) (1+q) (ha.add h')
    rw [List.append_assoc,List.append_assoc,show 1+q+(m:ℝ) = q+↑(m+1) by push_cast; ring] at hh
    exact hh

/-- Counting by addition contributes one pass, independent of the loop size. -/
theorem count (x : V) (k : ℕ) (a b : List Event) :
    First w u (a ++ (observe (tree (Ball.indexCost (K:=K) (X:=X) k).program) x).events ++ b)
      (.real k) := by
  rw [count_tree]
  apply First.embed
  have h : First w u [(.zero,x)] (.real 0) := Level.seed .zero
  have g := countdown x k le_rfl 0 h
  rw [zero_add] at g
  exact g

theorem literal (x : V) (k : ℕ) (h : k ≤ u) :
    Level w u l 0 (observe (tree (Model.Build.natural (K:=K) (X:=X) k).program) x).erase.eval.1 := by
  rw [nat_tree]
  exact Seed.nat k (h.trans (le_max_right ..))

end WLMI.BodyHeight
