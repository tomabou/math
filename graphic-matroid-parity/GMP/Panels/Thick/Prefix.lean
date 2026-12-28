import GMP.Near.Geo.Edit
import GMP.Near.Geo.Block

/-!
# Exact multiplicities in a sparse dyadic grid
-/

namespace GMP.Panels.Thick.Grid

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}


/-!
# Dynamic prefix counts for two token orders

The height is supplied once. The address of a dyadic box uses four
ordinary indices and a group number. Each update increments one cell
for each pair of scales. We count multiplicities, retaining ordinary
integer counts for use as subtree sizes as well as for parity.
-/

abbrev Box := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Scale := ℕ × ℕ × ℕ × ℕ
abbrev Domain := ℕ × ℕ

def mix (a b c : ℕ) := a*c+b

theorem mix_lt {a b c d : ℕ} (ha : a < d) (hb : b < c) : mix a b c < d*c := by
  have l := Nat.mul_le_mul_right c ha
  rw [Nat.succ_mul] at l
  unfold mix
  omega

theorem mix_inj {a b c d e : ℕ} (hb : b < c) (hd : d < c) :
    mix a b c = mix e d c ↔ a = e ∧ b = d := by
  refine ⟨fun eq => ?_,fun ⟨h,k⟩ => by rw [h,k]⟩
  have u : a ≤ e := le_of_not_gt (fun lt => by
    have v := mix_lt lt hd
    rw [← eq] at v
    exact (Nat.le_add_right _ _).not_gt v)
  have v : e ≤ a := le_of_not_gt (fun lt => by
    have v := mix_lt lt hb
    rw [eq] at v
    exact (Nat.le_add_right _ _).not_gt v)
  obtain rfl : a = e := le_antisymm u v
  exact ⟨rfl,Nat.add_left_cancel eq⟩

def space (h n : ℕ) := n * (h+1) * n * (h+1) * n

def address (h n : ℕ) (p : Box) :=
  mix (mix (mix (mix p.1 p.2.1 (h+1)) p.2.2.1 n) p.2.2.2.1 (h+1)) p.2.2.2.2 n

structure Fits (h n : ℕ) (p : Box) : Prop where
  lane : p.1 < n
  hor : p.2.1 ≤ h
  x : p.2.2.1 < n
  ver : p.2.2.2.1 ≤ h
  y : p.2.2.2.2 < n

theorem Fits.lt {p : Box} (a : Fits h n p) : address h n p < space h n :=
  mix_lt (mix_lt (mix_lt (mix_lt a.lane (Nat.lt_succ_of_le a.hor)) a.x)
    (Nat.lt_succ_of_le a.ver)) a.y

theorem Fits.inj {p q : Box} (a : Fits h n p) (b : Fits h n q) :
    address h n p = address h n q ↔ p = q := by
  simp only [address,mix_inj a.y b.y,mix_inj (Nat.lt_succ_of_le a.ver) (Nat.lt_succ_of_le b.ver),
    mix_inj a.x b.x,mix_inj (Nat.lt_succ_of_le a.hor) (Nat.lt_succ_of_le b.hor)]
  obtain ⟨k,i,x,j,y⟩ := p
  obtain ⟨k',i',x',j',y'⟩ := q
  simp [and_assoc]

def point (k x y i j : ℕ) : Box := (k,i,x/2^i,j,y/2^j)

def before (k x y i j : ℕ) : Box := (k,i,x/2^i-1,j,y/2^j-1)

def Used (x y i j : ℕ) := x/2^i % 2 = 1 ∧ y/2^j % 2 = 1

instance (x y i j : ℕ) : Decidable (Used x y i j) := by unfold Used; infer_instance

structure Small (n k x y : ℕ) : Prop where
  lane : k < n
  hor : x < n
  ver : y < n

theorem Small.point {k x y : ℕ} (a : Small n k x y) (li : i ≤ h) (lj : j ≤ h) :
    Fits h n (Grid.point k x y i j) :=
  ⟨a.lane,li,(Nat.div_le_self _ _).trans_lt a.hor,lj,(Nat.div_le_self _ _).trans_lt a.ver⟩

theorem Small.before {k x y : ℕ} (a : Small n k x y) (li : i ≤ h) (lj : j ≤ h) :
    Fits h n (Grid.before k x y i j) :=
  ⟨a.lane,li,(Nat.sub_le _ _).trans_lt ((Nat.div_le_self _ _).trans_lt a.hor),
    lj,(Nat.sub_le _ _).trans_lt ((Nat.div_le_self _ _).trans_lt a.ver)⟩
end GMP.Panels.Thick.Grid

namespace GMP.Panels.Thick.Grid

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}


def bump (s : Sparse) (a : ℕ) := put s a (s.value a+1)

@[simp] theorem bump_size (s : Sparse) (a : ℕ) : (bump s a).size = s.size := put_size _ _ _

theorem bump_value (s : Sparse) {a : ℕ} (ha : a < s.size) (b : ℕ) :
    (bump s a).value b = s.value b + if a = b then 1 else 0 := by
  change Geo.read (put s a (s.value a+1),b) = _
  rw [put_read ha]
  split
  next eq => subst b; rfl
  rw [Nat.add_zero]
  rfl

def stripe (h n k x y i : ℕ) (s : Sparse) (m : ℕ) :=
  Micro.sweep (fun j s => bump s (address h n (point k x y i j))) s m

def push (h n k x y : ℕ) (s : Sparse) (m : ℕ) :=
  Micro.sweep (fun i s => stripe h n k x y i s (h+1)) s m

def insert (h n k x y : ℕ) (s : Sparse) := push h n k x y s (h+1)

@[simp] theorem stripe_size (h n k x y i : ℕ) (s : Sparse) (m : ℕ) :
    (stripe h n k x y i s m).size = s.size := by
  induction m with
  | zero => rfl
  | succ m ih => rw [stripe,Micro.sweep,bump_size]; exact ih

@[simp] theorem push_size (h n k x y : ℕ) (s : Sparse) (m : ℕ) :
    (push h n k x y s m).size = s.size := by
  induction m with
  | zero => rfl
  | succ m ih => rw [push,Micro.sweep,stripe_size]; exact ih

@[simp] theorem insert_size (h n k x y : ℕ) (s : Sparse) :
    (insert h n k x y s).size = s.size := push_size _ _ _ _ _ _ _

def accepts (k x y : ℕ) (p : Box) := point k x y p.2.1 p.2.2.2.1 = p

instance (k x y : ℕ) (p : Box) : Decidable (accepts k x y p) := by
  unfold accepts; infer_instance

theorem step_match {i j : ℕ} {p : Box} :
    point k x y i j = p ↔ p.2.1 = i ∧ p.2.2.2.1 = j ∧ accepts k x y p := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩
  rintro ⟨rfl,rfl,e⟩
  exact e

theorem indicator_step (P : Prop) [Decidable P] (u m : ℕ) :
    (if u < m ∧ P then 1 else 0) + (if u = m ∧ P then 1 else 0) =
      if u < m+1 ∧ P then 1 else 0 := by
  by_cases hp : P
  · simp only [hp,and_true]; split_ifs <;> omega
  simp [hp]

theorem stripe_value {p : Box} (size : space h n ≤ s.size) (ok : Small n k x y)
    (a : Fits h n p) (li : i ≤ h) (lm : m ≤ h+1) :
    (stripe h n k x y i s m).value (address h n p) = s.value (address h n p) +
      if p.2.2.2.1 < m ∧ p.2.1 = i ∧ accepts k x y p then 1 else 0 := by
  induction m with
  | zero => simp [stripe,Micro.sweep]
  | succ m ih =>
    have act := ok.point li (show m ≤ h by omega)
    have em : point k x y i m = p ↔ p.2.2.2.1 = m ∧ p.2.1 = i ∧ accepts k x y p :=
      step_match.trans (and_left_comm)
    change (bump (stripe h n k x y i s m) (address h n (point k x y i m))).value _ = _
    rw [bump_value _ (show address h n (point k x y i m) < (stripe h n k x y i s m).size by
      rw [stripe_size]; exact act.lt.trans_le size)]
    simp only [act.inj a,em,ih (by omega),Nat.add_assoc,indicator_step]

theorem push_value {p : Box} (size : space h n ≤ s.size) (ok : Small n k x y)
    (a : Fits h n p) (lm : m ≤ h+1) :
    (push h n k x y s m).value (address h n p) = s.value (address h n p) +
      if p.2.1 < m ∧ accepts k x y p then 1 else 0 := by
  induction m with
  | zero => simp [push,Micro.sweep]
  | succ m ih =>
    have z : space h n ≤ (push h n k x y s m).size := by rw [push_size]; exact size
    change (stripe h n k x y m (push h n k x y s m) (h+1)).value _ = _
    rw [stripe_value z ok a (by omega) le_rfl,ih (by omega)]
    simp only [Nat.lt_succ_of_le a.ver,true_and,Nat.add_assoc,indicator_step]

theorem insert_value {p : Box} (size : space h n ≤ s.size) (ok : Small n k x y)
    (a : Fits h n p) :
    (insert h n k x y s).value (address h n p) = s.value (address h n p) +
      if accepts k x y p then 1 else 0 := by
  rw [insert,push_value size ok a le_rfl]
  simp only [Nat.lt_succ_of_le a.hor,true_and]
end GMP.Panels.Thick.Grid

namespace GMP.Panels.Thick.Grid

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}


def Inside (x y i : ℕ) := y/2^i%2 = 1 ∧ x/2^i = y/2^i-1
instance (x y i : ℕ) : Decidable (Inside x y i) := by unfold Inside; infer_instance

theorem inside_split (a : Inside x y i) : Split x y i := by
  rw [Split,next_high,next_high]
  unfold high
  unfold Inside at a
  have : 0 ≤ y/2^i/2 := Nat.zero_le _
  omega

theorem inside_count (le : y ≤ 2^h) :
    (∑ i ∈ range (h+1), if Inside x y i then 1 else 0) =
      if x < y then 1 else 0 := by
  split
  next lt =>
    obtain ⟨i,lt_i,odd,cover⟩ := Geo.Block.cover le lt
    have on : Inside x y i := ⟨odd,Geo.Block.locate.mp cover⟩
    rw [sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le lt_i)),ite_eq_left on]
    intro j _ ne
    exact ite_eq_right (fun hit => ne ((inside_split hit).unique (inside_split on)))
  next off =>
    apply sum_eq_zero
    intro i mi
    apply ite_eq_right
    intro a
    exact off (Geo.Block.covered (Geo.Block.picked (Nat.le_of_lt_succ (mem_range.mp mi)) a.1)
      (Geo.Block.locate.mpr a.2))

def fetch (h n k x y i j : ℕ) (s : Sparse) :=
  if Used x y i j then s.value (address h n (before k x y i j)) else 0

def query (h n k x y : ℕ) (s : Sparse) :=
  ∑ i ∈ range (h+1), ∑ j ∈ range (h+1), fetch h n k x y i j s

theorem empty (h n k x y m : ℕ) : query h n k x y (blank m) = 0 := by
  simp [query,fetch,show ∀ i, (blank m).value i = 0 from fun _ => rfl]

variable {q u v : ℕ}

def test (k x y q u v i j : ℕ) :=
  if k = q then (if Inside x u i then 1 else 0) * (if Inside y v j then 1 else 0) else 0

theorem fetch_insert (size : space h n ≤ s.size) (ok : Small n k x y)
    (chk : Small n q u v) (li : i ≤ h) (lj : j ≤ h) :
    fetch h n q u v i j (insert h n k x y s) =
      fetch h n q u v i j s + test k x y q u v i j := by
  have same : accepts k x y (before q u v i j) ↔
      k = q ∧ x/2^i = u/2^i-1 ∧ y/2^j = v/2^j-1 := by
    simp only [accepts,before,point,Prod.mk.injEq,true_and]
  simp only [fetch,insert_value size ok (chk.before li lj),same,test,Inside,Used]
  by_cases a : u/2^i%2 = 1
  · by_cases b : v/2^j%2 = 1
    · by_cases c : k = q
      · simp only [a,b,c,true_and,ite_true]
        split_ifs <;> simp_all
      simp [a,b,c]
    simp [b]
  simp [a]

theorem query_insert (size : space h n ≤ s.size) (ok : Small n k x y)
    (chk : Small n q u v) (le : n ≤ 2^h) :
    query h n q u v (insert h n k x y s) =
      query h n q u v s + if k = q ∧ x < u ∧ y < v then 1 else 0 := by
  have calc' : (∑ i ∈ range (h+1), ∑ j ∈ range (h+1), test k x y q u v i j) =
      if k = q ∧ x < u ∧ y < v then 1 else 0 := by
    by_cases eq : k = q
    · simp only [test,eq,ite_true,true_and,← mul_sum,← sum_mul,
        inside_count (x := x) (le_trans chk.hor.le le),
        inside_count (x := y) (le_trans chk.ver.le le)]
      split_ifs <;> simp_all
    simp [test,eq]
  rw [← calc',query,query,← sum_add_distrib]
  refine sum_congr rfl (fun i mi => ?_)
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun j mj => fetch_insert size ok chk
    (Nat.le_of_lt_succ (mem_range.mp mi)) (Nat.le_of_lt_succ (mem_range.mp mj)))
end GMP.Panels.Thick.Grid
