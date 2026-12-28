import GMP.Time.Search.PouchSort
import GMP.Time.Search.MinQueue

/-!
# One ascending stable pass by a base-r digit
-/

namespace GMP.Search.Radix

open GMP.Cost GMP.Queries.Digit Pouch

variable {n i j r k a b x y : ℕ} {l : List ℕ} {v : Array ℕ}

def digit (b r x : ℕ) := x/b%r
def ordered (b : ℕ) (v : List ℕ) := v.Pairwise (fun x y => x%b ≤ y%b)

theorem split (b r x : ℕ) : x%(b*r) = b*digit b r x + x%b := by
  rw [← Nat.div_add_mod (x%(b*r)) b, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  rfl

theorem carry (h : 0 < b) (r : ℕ) (p : digit b r x < digit b r y) :
    x%(b*r) ≤ y%(b*r) := by
  rw [split,split]
  have t := Nat.mul_le_mul_left b p
  rw [Nat.mul_succ] at t
  have k := Nat.mod_lt x h
  omega

theorem same (r : ℕ) (t : x%b ≤ y%b) (p : digit b r x = digit b r y) :
    x%(b*r) ≤ y%(b*r) := by
  rw [split,split,p]
  exact Nat.add_le_add_left t _

theorem ordered.first (v : List ℕ) : ordered 1 v := by
  rw [ordered,List.pairwise_iff_getElem]
  intro x y u v k
  rw [Nat.mod_one,Nat.mod_one]

theorem ordered.pass (g : ordered b l) (h : 0 < b) (r : ℕ) :
    ordered (b*r) (group (digit b r) r l) := by
  apply group_pairwise _ (fun _ _ _ _ => carry h _)
  intro i _
  apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter _ g)
  intro x y m a v
  exact same r v ((bins_mem.mp m).2.trans (bins_mem.mp a).2.symm)

theorem ordered.all (g : ordered b l) (h : ∀ x ∈ l, x < b) :
    l.Pairwise (· ≤ ·) := by
  refine List.Pairwise.imp_of_mem ?_ g
  intro x y a c t
  simpa only [Nat.mod_eq_of_lt (h x a),Nat.mod_eq_of_lt (h y c)] using t

end GMP.Search.Radix

/-!
# Repeated digit passes from the least significant digit
-/

namespace GMP.Search.Radix

open GMP.Cost GMP.Queries.Digit Pouch

variable {n i j r k a b x y : ℕ} {l : List ℕ} {v : Array ℕ}

abbrev Data := (ℕ × ℕ) × Array ℕ

def read (z : (ℕ × ℕ) × ℕ) :=
  Cost.bind (Cost.div z.2 z.1.1) fun x =>
  Cost.mod x z.1.2

def step (z : Data) : Run Data :=
  Cost.bind (Pouch.sort read 0 ((z.1,z.1.2),z.2)) fun u =>
  Cost.bind (Cost.mul u.1.1 u.1.2) fun t =>
  ret ((t,u.1.2),u.2)

def run : ℕ → Data → Run Data
  | 0 => fun z => ret z
  | k+1 => fun z => Cost.bind (run k z) step

theorem read_expr : Expr Bit read := by certify_cost

theorem step_checked : Checked Bit step := by
  certify_cost [Pouch.sort_checked 0 .index read_expr]

theorem run_checked (k : ℕ) : Checked Bit (run k) := by
  induction k with
  | zero => exact .value .arg
  | succ k ih => exact .pipe ih step_checked

theorem read_eq (b r x : ℕ) : read ((b,r),x) = (digit b r x,3) := rfl

attribute [local irreducible] Pouch.sort

theorem step_spec (h : 0 < r) (g : 0 < b) (k : ordered b v.toList) :
    ∃ q d, step ((b,r),v) = (((b*r,r),q),d) ∧
      q.toList.Perm v.toList ∧ ordered (b*r) q.toList ∧
      d ≤ 105 + 62*r + 303*v.size := by
  have w : Keys read (b,r) (digit b r) r 3 v.toList :=
    ⟨fun _ _ => rfl,fun _ _ => le_rfl,fun _ _ => Nat.mod_lt _ h⟩
  obtain ⟨d,t,m⟩ := sort_spec 0 w
  refine ⟨(group (digit b r) r v.toList).toArray,d+(1+0+1)+1,?_,?_,?_,by omega⟩
  · simp only [step,Cost.bind,t,Cost.mul,ret]
  · rw [List.toList_toArray]
    exact group_perm w.small
  rw [List.toList_toArray]
  exact k.pass g r

theorem run_spec (h : 0 < r) (k : ℕ) (v : Array ℕ) :
    ∃ q d, run k ((1,r),v) = (((r^k,r),q),d) ∧
      q.toList.Perm v.toList ∧ ordered (r^k) q.toList ∧
      d ≤ k * (106 + 62*r + 303*v.size) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨_,_,rfl,List.Perm.refl _,ordered.first _,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨q,d,t,p,g,m⟩ := ih
    obtain ⟨w,c,s,u,b,z⟩ := step_spec h (pow_pos h _) g
    have len := p.length_eq
    rw [Array.length_toList,Array.length_toList] at len
    rw [pow_succ,Nat.succ_mul]
    refine ⟨_,d+c+1,?_,u.trans p,b,by omega⟩
    simp only [run,Cost.bind,t,s]

end GMP.Search.Radix

/-!
# Sorting all keys in the polynomial day range
-/

namespace GMP.Search.Radix

open GMP.Cost GMP.Queries.Digit Pouch

variable {n i j r k a b x y : ℕ} {l : List ℕ} {v : Array ℕ}

def limit (r : ℕ) := r^64

def sort (z : ℕ × Array ℕ) : Run (Array ℕ) := Cost.bind (run 64 ((1,z.1),z.2)) fun q => ret q.2

theorem sort_checked : Checked Bit sort := by certify_cost [run_checked 64]

attribute [local irreducible] run

theorem sort_spec (g : 0 < r) (h : ∀ x ∈ v, x < limit r) :
    let a := sort (r,v)
    a.1.toList.Perm v.toList ∧ a.1.toList.Pairwise (· ≤ ·) ∧
      a.2 ≤ 6785 + 3968*r + 19392*v.size := by
  obtain ⟨q,d,t,p,k,pr⟩ := run_spec g 64 v
  have m := k.all (fun x e => h x (by simpa using p.mem_iff.mp e))
  simp only [sort,Cost.bind,t,ret]
  exact ⟨p,m,by omega⟩

def rate (n : ℕ) := 1 + Time.width n / 4
def radix (n : ℕ) := 2 ^ rate n

def prepare (n : ℕ) :=
  Cost.bind (Outer.bits n) fun w =>
  Cost.bind (Cost.div w 4) fun a =>
  Cost.bind (Cost.add 1 a) fun h =>
  Cost.bind (Cost.Chunk.scale h) fun u =>
  ret u.2

theorem prepare_checked : Checked Bit prepare := by
  certify_cost [Tournament.bits_checked,Cost.Chunk.scale_checked (F:=Bit)]

theorem prepare_spec (n : ℕ) :
    (prepare n).1 = radix n ∧ (prepare n).2 ≤ 18+10*Time.width n := by
  obtain ⟨e,b⟩ := Outer.bits_spec n
  simp only [prepare,Cost.bind,e,Cost.div,Cost.add,Cost.Chunk.scale_eq,ret,radix,rate]
  exact ⟨trivial,by omega⟩

theorem pos (n : ℕ) : 0 < radix n := pow_pos (by decide) _

theorem enough (n : ℕ) : (32*(2*n)^4)^2 < limit (radix n) := by
  have t : 2*n ≤ 2^Time.width n := Nat.le_pow_clog (by decide : 1 < 2) _
  calc
    _ ≤ (2^5*(2^Time.width n)^4)^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t _)) _
    _ = 2^((5 + Time.width n * 4) * 2) := by rw [← pow_mul,← pow_add,← pow_mul]
    _ < 2^(rate n*64) := by
      apply Nat.pow_lt_pow_right (by decide : 1 < 2)
      unfold rate
      omega
    _ = _ := pow_mul ..

end GMP.Search.Radix

/-!
# The daily bucket allowance
-/

namespace GMP.Search.Radix

open GMP.Cost GMP.Queries.Digit Pouch

variable {n i j r k a b x y : ℕ} {l : List ℕ} {v : Array ℕ}

theorem fourth (h : 0 < n) : radix n ^ 4 ≤ 64*n := by
  have p := Time.width_pos h
  have t : 2^((Time.width n).pred) < 2*n :=
    Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega)
  calc
    _ = 2^(rate n * 4) := (pow_mul ..).symm
    _ ≤ 2^((Time.width n).pred+5) := Nat.pow_le_pow_right (by decide) (by unfold rate; rw [Nat.pred_eq_sub_one]; omega)
    _ ≤ _ := by rw [pow_add]; omega

theorem price (h : 0 < n) : (radix n : ℝ) ≤ 3*Time.scale n (1/4) := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0)
    (mul_nonneg (by norm_num) (Time.scale_nonneg _ _))
  rw [mul_pow,Time.scale_pow,show (1/4 : ℝ)*(4:ℕ) = 1 by norm_num,Time.scale_one]
  have u : (3:ℕ)^4*n = 81*n := rfl
  exact_mod_cast (show radix n ^ 4 ≤ 3^4*n by rw [u]; have := fourth h; omega)

theorem name_limit (w : b ≤ 32*(2*n)^4) (h : i < b) (p : j < b) :
    b*i+j+1 < limit (radix n) := by
  have t := Nat.mul_le_mul_left b h
  rw [Nat.mul_succ] at t
  refine lt_of_le_of_lt ?_ (enough n)
  refine le_trans ?_ (Nat.pow_le_pow_left w 2)
  rw [pow_two]
  omega

end GMP.Search.Radix

