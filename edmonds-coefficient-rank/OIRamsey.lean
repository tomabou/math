import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Option

/-!
# Finite Ramsey extraction with ordered embeddings

The input colors increasing tuples of every length up to a fixed arity.
We give an explicit finite bound. First make colors of fixed arity
depend only on the first vertex, then thin by the pigeonhole principle.
Finally iterate over the requested arities.
-/

set_option autoImplicit false
namespace OI

section Embeddings
variable {m n p : ℕ}

private def addHead (f : Fin m ↪o Fin n) : Fin (m+1) ↪o Fin (n+1) :=
  OrderEmbedding.ofStrictMono (Fin.cases 0 fun i => (f i).succ) (by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j => simp
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
      | succ j => simpa using f.strictMono (Fin.succ_lt_succ_iff.mp hij))

private theorem addHead_zero (f : Fin m ↪o Fin n) : addHead f 0 = 0 := rfl

private theorem addHead_succ (f : Fin m ↪o Fin n) (i : Fin m) :
    addHead f i.succ = (f i).succ := rfl

private theorem addHead_comp (f : Fin m ↪o Fin n) (g : Fin n ↪o Fin p) :
    (addHead f).trans (addHead g) = addHead (f.trans g) := by
  apply RelEmbedding.ext
  intro i
  cases i using Fin.cases <;> rfl

private theorem succ_comp (f : Fin m ↪o Fin n) :
    (Fin.succOrderEmb m).trans (addHead f) = f.trans (Fin.succOrderEmb n) := by
  apply RelEmbedding.ext
  intro i
  rfl

private theorem fullTail (f : Fin (m+1) ↪o Fin (n+1)) (h : f 0 = 0) :
    ∃ g : Fin m ↪o Fin n, f = addHead g := by
  have ne (i : Fin m) : f i.succ ≠ 0 :=
    (h.symm ▸ f.strictMono (Fin.succ_pos i) : (0 : Fin (n+1)) < f i.succ).ne'
  let g : Fin m ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun i => (f i.succ).pred (ne i)) (by
      intro i j hij
      exact Fin.pred_lt_pred_iff.mpr (f.strictMono (Fin.strictMono_succ hij)))
  refine ⟨g, RelEmbedding.ext ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i => exact (Fin.succ_pred _ (ne i)).symm

private theorem skipTail (f : Fin (m+1) ↪o Fin (n+1)) (h : f 0 ≠ 0) :
    ∃ g : Fin (m+1) ↪o Fin n, f = g.trans (Fin.succOrderEmb n) := by
  have ne (i : Fin (m+1)) : f i ≠ 0 :=
    (lt_of_lt_of_le (Fin.pos_iff_ne_zero.mpr h) (f.monotone (Fin.zero_le i))).ne'
  let g : Fin (m+1) ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun i => (f i).pred (ne i)) (by
      intro i j hij
      exact Fin.pred_lt_pred_iff.mpr (f.strictMono hij))
  exact ⟨g, RelEmbedding.ext fun i => (Fin.succ_pred _ (ne i)).symm⟩

end Embeddings

/-- Size sufficient to make an (a+1)-tuple coloring depend only on
the first vertex, given a bound for arity a. -/
def preBound (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => u (preBound u k) + 1

/-- Size sufficient to make every a-tuple on k chosen vertices have
the same color from among c available colors. -/
def singleBound (c : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun k => k
  | a+1 => fun k => preBound (singleBound c a) ((c+1)*k)

section Single

/-- On the selected ordered subset, the color depends only on the first
vertex of the chosen tuple. -/
private theorem prehomogeneous (a c : ℕ) (u : ℕ → ℕ)
    (small : ∀ k n, u k ≤ n → ∀ col : (Fin a ↪o Fin n) → Fin c,
      ∃ i : Fin k ↪o Fin n, ∀ f g : Fin a ↪o Fin k, col (f.trans i) = col (g.trans i))
    (k n : ℕ) (hn : preBound u k ≤ n)
    (col : (Fin (a+1) ↪o Fin n) → Fin c) :
    ∃ i : Fin k ↪o Fin n, ∀ f g : Fin (a+1) ↪o Fin k,
      f 0 = g 0 → col (f.trans i) = col (g.trans i) := by
  induction k generalizing n with
  | zero =>
    exact ⟨Fin.castLEOrderEmb (Nat.zero_le _), fun f _ _ => Fin.elim0 (f 0)⟩
  | succ k ih =>
    cases n with
    | zero => simp [preBound] at hn
    | succ n =>
      let m := preBound u k
      have hmn : u m ≤ n := Nat.le_of_succ_le_succ hn
      obtain ⟨j,hj⟩ := small m n hmn (fun f => col (addHead f))
      obtain ⟨l,hl⟩ := ih m le_rfl (fun f =>
        col ((f.trans j).trans (Fin.succOrderEmb n)))
      refine ⟨addHead (l.trans j), ?_⟩
      intro f g eq
      by_cases h : f 0 = 0
      · obtain ⟨f',rf⟩ := fullTail f h
        obtain ⟨g',rg⟩ := fullTail g (eq.symm.trans h)
        rw [rf,rg,addHead_comp,addHead_comp]
        exact hj (f'.trans l) (g'.trans l)
      · obtain ⟨f',rf⟩ := skipTail f h
        obtain ⟨g',rg⟩ := skipTail g (fun e => h (eq.trans e))
        have ep : f' 0 = g' 0 := by
          rw [rf,rg] at eq
          exact (Fin.succOrderEmb k).injective eq
        have use (p : Fin (a+1) ↪o Fin k) :
            (p.trans (Fin.succOrderEmb k)).trans (addHead (l.trans j)) =
            ((p.trans l).trans j).trans (Fin.succOrderEmb n) := by
          change p.trans ((Fin.succOrderEmb k).trans (addHead (l.trans j))) = _
          rw [succ_comp]
          rfl
        rw [rf,rg,use,use]
        exact hl f' g' ep

/-- A first-vertex-dependent coloring defines a partial vertex coloring.
Use none for a vertex that cannot begin a tuple. -/
private theorem selectByHead (a c k : ℕ)
    (col : (Fin (a+1) ↪o Fin ((c+1)*k)) → Fin c)
    (dep : ∀ f g, f 0 = g 0 → col f = col g) :
    ∃ i : Fin k ↪o Fin ((c+1)*k), ∀ f g : Fin (a+1) ↪o Fin k,
      col (f.trans i) = col (g.trans i) := by
  classical
  let M := (c+1)*k
  let starts (v : Fin M) := ∃ f : Fin (a+1) ↪o Fin M, f 0 = v
  let label (v : Fin M) : Option (Fin c) :=
    if hv : starts v then some (col (Classical.choose hv)) else none
  have label_eq (f : Fin (a+1) ↪o Fin M) : label (f 0) = some (col f) := by
    have yes : starts (f 0) := ⟨f,rfl⟩
    dsimp only [label]
    rw [dif_pos yes]
    exact congrArg some (dep _ _ (Classical.choose_spec yes))
  have bound : Fintype.card (Option (Fin c)) * k ≤ Fintype.card (Fin M) := by
    simp [M]
  obtain ⟨color, hcolor⟩ := Fintype.exists_le_card_fiber_of_mul_le_card label bound
  obtain ⟨s,hs,he⟩ := Finset.exists_subset_card_eq hcolor
  let i := s.orderEmbOfFin he
  have hi (v : Fin k) : label (i v) = color :=
    (Finset.mem_filter.mp (hs (s.orderEmbOfFin_mem he v))).2
  refine ⟨i, ?_⟩
  intro f g
  apply Option.some.inj
  rw [← label_eq, ← label_eq]
  exact (hi (f 0)).trans (hi (g 0)).symm

theorem singleRamsey (c a k n : ℕ) (hn : singleBound c a k ≤ n)
    (col : (Fin a ↪o Fin n) → Fin c) :
    ∃ i : Fin k ↪o Fin n, ∀ f g : Fin a ↪o Fin k, col (f.trans i) = col (g.trans i) := by
  induction a generalizing k n with
  | zero =>
    refine ⟨Fin.castLEOrderEmb hn, ?_⟩
    intro f g
    exact congrArg col (RelEmbedding.ext fun i => Fin.elim0 i)
  | succ a ih =>
    obtain ⟨j,hj⟩ := prehomogeneous a c (singleBound c a) ih ((c+1)*k) n hn col
    obtain ⟨i,hi⟩ := selectByHead a c k (fun f => col (f.trans j)) hj
    exact ⟨i.trans j,fun f g => hi f g⟩

end Single

/-- Simultaneous bound, first extracting the highest arity. -/
def ramseyBound (K : ℕ) (C : ℕ → ℕ) : ℕ → ℕ
  | 0 => K
  | a+1 => singleBound (C (a+1)) (a+1) (ramseyBound K C a)

/-- Ordered finite Ramsey theorem with a computable bound. -/
theorem ramseyBound_spec (K : ℕ) (C : ℕ → ℕ) (a n : ℕ) (hn : ramseyBound K C a ≤ n)
    (col : ∀ t, t ≤ a → (Fin t ↪o Fin n) → Fin (C t)) :
    ∃ i : Fin K ↪o Fin n, ∀ t (ht : t ≤ a) (f g : Fin t ↪o Fin K),
      col t ht (f.trans i) = col t ht (g.trans i) := by
  induction a generalizing n with
  | zero =>
    refine ⟨Fin.castLEOrderEmb hn, ?_⟩
    intro t ht f g
    obtain rfl := Nat.eq_zero_of_le_zero ht
    exact congrArg (col 0 ht) (RelEmbedding.ext fun i => Fin.elim0 i)
  | succ a ih =>
    let m := ramseyBound K C a
    obtain ⟨j,hj⟩ := singleRamsey (C (a+1)) (a+1) m n hn (col (a+1) le_rfl)
    obtain ⟨i,hi⟩ := ih m le_rfl
      (fun t ht f => col t (Nat.le_succ_of_le ht) (f.trans j))
    refine ⟨i.trans j, ?_⟩
    intro t ht f g
    rcases Nat.lt_or_eq_of_le ht with lt | rfl
    · exact hi t (Nat.le_of_lt_succ lt) f g
    · exact hj (f.trans i) (g.trans i)

/-- Simultaneous finite Ramsey theorem for all arities through a. -/
theorem finiteRamsey (K : ℕ) (C : ℕ → ℕ) (a : ℕ) :
    ∃ L, ∀ n ≥ L, ∀ col : ∀ t, t ≤ a → (Fin t ↪o Fin n) → Fin (C t),
      ∃ i : Fin K ↪o Fin n, ∀ t (ht : t ≤ a) (f g : Fin t ↪o Fin K),
        col t ht (f.trans i) = col t ht (g.trans i) :=
  ⟨ramseyBound K C a, ramseyBound_spec K C a⟩

end OI
