import WLMI.WeightBits.SetupValues

/-!
# The actual fold and complete binary recursion of the compiler

The history for a fold uses exactly the accumulator passed to the next
call by Gen.iterations. The binary history uses the first result in the
pivot, the pivot result in the second subtree, and both children in merge.
-/

namespace WLMI.WeightBits.SetupBits
open Setup Model

variable {α : Type} {k b n t i v w : ℕ} {l l' : List Tick}

theorem Out.pipe (p : Out k b l v t) (q : Out k (grow k b t) l' w n) :
    Out k b (l++l') w (t+n) :=
  (p.join q).weaken (le_max_right ..) le_rfl

theorem Out.mark (p : Out k b l v t) (i : ℕ) (hi : i ≤ 2^b) :
    Out k b (l++[⟨0,i⟩]) v (t+1) := by
  have hh := p.same (Nat.le_succ t)
  refine ⟨by simp [p.length],hh.value,?_⟩
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · exact hh.records _ h
  · obtain rfl := List.mem_singleton.mp h
    exact hi.trans (Nat.pow_le_pow_right (by decide) (grow_ge ..))

theorem spread {x : ℕ} (h : x ≤ 2^b) {c : ℕ} (hc : b ≤ c) : x ≤ 2^c :=
  h.trans (Nat.pow_le_pow_right (by decide) hc)

variable (f : ℕ → α → α × ℕ) (lf : ℕ → α → List Tick)
  (start : α × ℕ) (init : List Tick)

def iterTrace : ℕ → List Tick
  | 0 => init
  | n+1 => iterTrace n ++ [⟨0,n⟩] ++ lf n (Gen.iterations f start n).1

theorem iter_out (size : α → ℕ) (hn : n ≤ 2^b)
    (h0 : Allowed k init → Out k b init (size start.1) start.2)
    (hbody : ∀ (c i : ℕ) (x : α), b ≤ c → i ≤ 2^c → size x ≤ 2^c →
      Allowed k (lf i x) → Out k c (lf i x) (size (f i x).1) (f i x).2)
    (hs : Allowed k (iterTrace f lf start init n)) :
    Out k b (iterTrace f lf start init n) (size (Gen.iterations f start n).1)
      (Gen.iterations f start n).2 := by
  induction n with
  | zero =>
    rw [iterTrace] at hs ⊢
    simp only [Gen.iterations,addCost]
    exact (h0 hs).same (by omega)
  | succ n ih =>
    rw [iterTrace,Allowed.append,Allowed.append] at hs
    have hn' : n ≤ 2^b := by omega
    have left := (ih hn' hs.1.1).mark n hn'
    have right := hbody _ n _ (grow_ge ..) (spread hn' (grow_ge ..)) left.value hs.2
    rw [iterTrace, Gen.iterations]
    exact (left.pipe right).same (by simp only [addCost]; omega)

section Binary

variable (g : ℕ → α → α × ℕ) (p : ℕ → ℕ → α → α × ℕ)
  (m : ℕ → ℕ → α → α → α × ℕ)
  (lg : ℕ → α → List Tick) (lp : ℕ → ℕ → α → List Tick)
  (lm : ℕ → ℕ → α → α → List Tick)

/-- The extra record at a fork charges one tick for the control numbers.
The larger child index bounds both child indices. -/
def walkTrace : ℕ → ℕ → α → List Tick
  | 0,i,x => lg i x
  | n+1,i,x =>
    let a := Gen.traverse g p m n (2*i+1) x
    let z := p n i a.1
    let u := Gen.traverse g p m n (2*i) z.1
    [⟨0,max (n+1) (2*i+1)⟩] ++ walkTrace n (2*i+1) x ++ lp n i a.1 ++
      walkTrace n (2*i) z.1 ++ lm n i a.1 u.1

theorem fork (hn : n+1 ≤ 2^b) (hi : i ≤ 2^b) (k : ℕ) :
    Out k b [⟨0,max (n+1) (2*i+1)⟩] (2*i+1) 1 := by
  have he : 2*i+1 ≤ 2^(grow k b 1) := by
    have h : 2*i+1 ≤ 2^(b+2) := by
      rw [Nat.pow_add]
      have := Nat.two_pow_pos b
      omega
    exact spread h (by simp [grow])
  refine ⟨le_rfl,he,?_⟩
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact max_le (spread hn (grow_ge ..)) he

theorem walk_out (size : α → ℕ)
    (hg : ∀ (c i : ℕ) (x : α), b ≤ c → i ≤ 2^c → size x ≤ 2^c →
      Allowed k (lg i x) → Out k c (lg i x) (size (g i x).1) (g i x).2)
    (hp : ∀ (c n i : ℕ) (x : α), b ≤ c → n ≤ 2^c → i ≤ 2^c → size x ≤ 2^c →
      Allowed k (lp n i x) → Out k c (lp n i x) (size (p n i x).1) (p n i x).2)
    (hm : ∀ (c n i : ℕ) (x y : α), b ≤ c → n ≤ 2^c → i ≤ 2^c → size x ≤ 2^c →
      size y ≤ 2^c → Allowed k (lm n i x y) →
      Out k c (lm n i x y) (size (m n i x y).1) (m n i x y).2)
    {c : ℕ} (x : α) (hc : b ≤ c) (hn : n ≤ 2^c) (hi : i ≤ 2^c) (hx : size x ≤ 2^c)
    (hs : Allowed k (walkTrace g p m lg lp lm n i x)) :
    Out k c (walkTrace g p m lg lp lm n i x) (size (Gen.traverse g p m n i x).1)
      (Gen.traverse g p m n i x).2 := by
  induction n generalizing c i x with
  | zero =>
    rw [walkTrace] at hs ⊢
    simp only [Gen.traverse,addCost]
    exact (hg _ _ _ hc hi hx hs).same (by omega)
  | succ n ih =>
    simp only [walkTrace,Allowed.append] at hs
    have hn' : n ≤ 2^c := by omega
    have u₀ := fork hn hi k
    have u₁ := u₀.pipe (ih x (hc.trans (grow_ge ..)) (spread hn' (grow_ge ..))
      u₀.value (spread hx (grow_ge ..)) hs.1.1.1.2)
    have u₂ := u₁.pipe (hp _ _ _ _ (hc.trans (grow_ge ..))
      (spread hn' (grow_ge ..)) (spread hi (grow_ge ..)) u₁.value hs.1.1.2)
    have mid : 2*i ≤ 2^(grow k c (1 + (Gen.traverse g p m n (2*i+1) x).2 +
        (p n i (Gen.traverse g p m n (2*i+1) x).1).2)) :=
      spread ((Nat.le_succ _).trans u₀.value) (grow_mono _ _ (by omega))
    have u₃ := u₂.pipe (ih _ (hc.trans (grow_ge ..)) (spread hn' (grow_ge ..))
      mid u₂.value hs.1.2)
    have u₄ := u₃.pipe (hm _ _ _ _ _ (hc.trans (grow_ge ..))
      (spread hn' (grow_ge ..)) (spread hi (grow_ge ..))
      (spread u₁.value (grow_mono _ _ (by omega))) u₃.value hs.2)
    rw [walkTrace, Gen.traverse]
    exact u₄.same (by simp only [addCost]; omega)

end Binary
end WLMI.WeightBits.SetupBits
