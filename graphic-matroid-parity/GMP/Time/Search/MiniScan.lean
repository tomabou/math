import GMP.Time.Search.MiniBuild

/-!
# Dimensions, address ranges and terminal selection
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

variable {X : Type} {task : X × ℕ → Run Bool} {x : X} {N fee : ℕ} {P : ℕ → Prop}

theorem scan_loop (h : ∀ i < N, ((task (x,i)).1 = true ↔ P i) ∧ (task (x,i)).2 ≤ fee)
    (n : ℕ) (hn : n ≤ N) :
    let z := Cost.loop n (fun i x => advance task (i,x)) ((x,N),1,0,0)
    z.1.1 = (x,N) ∧ Content P n z.1.2 ∧ z.2 ≤ 1+n*(fee+11) := by
  induction n with
  | zero => exact ⟨rfl,Content.zero _,by simp⟩
  | succ n ih =>
    obtain ⟨eq,ok,price⟩ := ih (by omega)
    obtain ⟨cell,bound⟩ := h n hn
    obtain ⟨c,fee'⟩ := ok.succ _ cell
    rw [Cost.loop_succ]
    generalize Cost.loop n (fun i y => advance task (i,y)) ((x,N),1,0,0) = z at eq c price fee' ⊢
    simp only [advance,Cost.bind,ret,eq,Nat.succ_mul]
    exact ⟨trivial,c,by omega⟩

theorem scan_spec (h : ∀ i < N, ((task (x,i)).1 = true ↔ P i) ∧ (task (x,i)).2 ≤ fee) :
    let z := scan task (x,N)
    Content P N z.1 ∧ z.2 ≤ 3+N*(fee+11) := by
  obtain ⟨_,c,p⟩ := scan_loop h _ le_rfl
  exact ⟨c,by simp only [scan,Cost.bind,ret]; omega⟩

abbrev Rel := ℕ → ℕ → Prop

def width (k : ℕ) := k*k
def limit (k : ℕ) := 2^(width k)
def cell (k i j : ℕ) := k*i+j
def denotes (k w : ℕ) : Rel := fun i j => w.testBit (cell k i j) = true

structure Represents (k w : ℕ) (R : Rel) : Prop where
  small : w < limit k
  read : ∀ i < k, ∀ j < k, denotes k w i j ↔ R i j

def flatten (k : ℕ) (R : Rel) := fun i => R (i/k) (i%k)

variable {k i j t : ℕ} {z : Lane} {R : Rel}

theorem limit_pos (k : ℕ) : 0 < limit k := Nat.two_pow_pos _

theorem cell_lt (hi : i < k) (hj : j < k) : cell k i j < width k := by
  have le := Nat.mul_le_mul_left k hi
  rw [Nat.mul_succ] at le
  unfold cell width
  omega

theorem split_cell (hj : j < k) : cell k i j / k = i ∧ cell k i j % k = j := by
  have pos : 0 < k := by omega
  unfold cell
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hj,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hj,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem coordinates (e : t < width k) : t/k < k ∧ t%k < k ∧ cell k (t/k) (t%k) = t := by
  have pos : 0 < k := by by_contra! n; simp [width,Nat.eq_zero_of_le_zero n] at e
  exact ⟨(Nat.div_lt_iff_lt_mul pos).mpr e,Nat.mod_lt _ pos,Nat.div_add_mod _ _⟩

theorem Content.matrix (v : Content (flatten k R) (width k) z) : Represents k z.2.1 R := by
  refine ⟨v.valid,?_⟩
  intro i hi j hj
  rw [denotes,v.bit _ (cell_lt hi hj),flatten,(split_cell hj).1,(split_cell hj).2]

end GMP.Search.Mini

