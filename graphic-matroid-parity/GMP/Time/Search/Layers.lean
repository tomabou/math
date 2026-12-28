import GMP.Time.Search.Catalog

/-!
# Sites on a grouped route

An internal site at layer h has depth exactly h times the stride,
even if a different route has already terminated at a shallower leaf.
The route keeps the latter leaf as padding.
-/

namespace GMP.Search.Geometry.Flight

open GMP.Cluster

def position (s : Store) (K d e : ℕ) : ℕ → ℕ
  | 0 => K
  | h+1 => Stride.landing s d (position s K d e h) e

def steps (H d : ℕ) := H/d + 1

def marked (s : Store) (p : Ink) (i : ℕ) := ∃ f, listed (marks s p) f ∧ owns s i f

def moving (s : Store) (N : ℕ) (p : Ink) (i : ℕ) := N < i ∧ marked s p i

variable {s : Store} {N K H d i j e f h k : ℕ} {p : Ink} (L : Layout s N K H)
include L

theorem smaller (hi : i ≤ K) (b : Bool) : Stride.child s i b ≤ i := by
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · rw [Stride.missing L]
  by_cases low : i ≤ N
  · rw [Stride.padded L ⟨pos,low⟩]
    split <;> omega
  have q := L.junction _ (by omega) hi
  rcases Stride.branch q b with u|u
  · exact u.trans_le (q.left_lt L ⟨pos,hi⟩).le
  exact u.trans_le (q.right_lt L ⟨pos,hi⟩).le

theorem nonincreasing (hi : i ≤ K) (j d : ℕ) : Stride.down s d i j ≤ i := by
  induction d generalizing i j with
  | zero => exact le_rfl
  | succ d ih => exact (ih (Stride.small L hi _) _).trans (smaller L hi _)

theorem bound (d e h : ℕ) : position s K d e h ≤ K := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact Stride.down_small L ih _ _

theorem next_le (d e h : ℕ) : position s K d e (h+1) ≤ position s K d e h :=
  nonincreasing L (bound L _ _ _) _ _

theorem contains (he : Valid N e) (d h : ℕ) : owns s (position s K d e h) e := by
  induction h with
  | zero =>
    have a : (node s K).first = 1 := congrArg Prod.fst L.full
    have b : (node s K).past = N+1 := congrArg Prod.snd L.full
    exact ⟨a.trans_le he.1,(Nat.lt_succ_of_le he.2).trans_eq b.symm⟩
  | succ h ih => exact Stride.landed L (bound L _ _ _) ih d

theorem stage (d e h : ℕ) (big : N < position s K d e h) :
    (node s (position s K d e h)).depth = h*d := by
  induction h with
  | zero => exact L.origin.1.trans (zero_mul _).symm
  | succ h ih =>
    have ok := bound L d e h
    have pos : 0 < position s K d e (h+1) := Nat.zero_lt_of_lt big
    have good : Valid K (position s K d e (h+1)) := ⟨pos,bound L _ _ _⟩
    rw [position,Stride.landing] at good
    have step := (Stride.down_origin L ok good).2.2.resolve_left (Nat.not_le.mpr big)
    rw [position,Stride.landing,step,ih (big.trans_le (next_le L _ _ _)),Nat.succ_mul]

theorem within (hd : 0 < d) (big : N < position s K d e h) : h < steps H d := by
  have ht := L.height _ ⟨Nat.zero_lt_of_lt big,bound L _ _ _⟩
  rw [stage L _ _ _ big] at ht
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr ht)

theorem same_stage (hd : 0 < d) (big : N < position s K d e h)
    (eq : position s K d e h = position s K d f k) : h = k := by
  have a := stage L _ _ _ big
  rw [eq,stage L _ _ _ (eq ▸ big)] at a
  exact Nat.eq_of_mul_eq_mul_right hd a.symm

theorem next_owns (here : owns s (position s K d e (h+1)) f) :
    owns s (position s K d e h) f ∧ position s K d f h = position s K d e h →
      position s K d f (h+1) = position s K d e (h+1) := by
  intro eq
  have r := Stride.from_rank L (bound L _ _ _) (Stride.route_lt s e d _) here
  simp only [position,Stride.landing,eq.2,r.2]

theorem above (here : owns s (position s K d e (h+1)) f) :
    owns s (position s K d e h) f :=
  (Stride.from_rank L (bound L _ _ _) (Stride.route_lt s e d _) here).1

theorem route_unique (here : owns s (position s K d e h) f) :
    position s K d f h = position s K d e h := by
  induction h with
  | zero => rfl
  | succ h ih => exact next_owns L here ⟨above L here,ih (above L here)⟩

theorem earlier (le : h ≤ k) (now : moving s N p (position s K d e k)) :
    moving s N p (position s K d e h) := by
  induction k,le using Nat.le_induction with
  | base => exact now
  | succ v _ ih =>
    obtain ⟨big,f,mem,here⟩ := now
    exact ih ⟨big.trans_le (next_le L _ _ _),f,mem,above L here⟩

end GMP.Search.Geometry.Flight

