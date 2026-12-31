import Rank2.OnlineExtension.Power
import Rank2.OnlineExtension.Closure

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExtension.Span
open Online
open UniformDense (Post)
variable {d m n p e q a b c i j k u v r w N : ℕ}
variable {K : Type} [Field K] {x y z : K} {B : List (K × K)}

/-- The two counters are carried as integers. No step computes a list
length, a logarithm, or an unbounded power. The stored cardinal is
multiplied by p only when it was strictly below d. -/
structure Pool (K : Type) [Field K] (p d : ℕ) where
  cols : List (K × K)
  count : ℕ
  card : ℕ
  valid : Valid p cols
  length : count = cols.length
  eqn : card = size p cols
  bound : count ≤ limit d

namespace Pool
variable {s u v : Pool K p d}

def empty (K : Type) [Field K] (p d : ℕ) : Pool K p d :=
  ⟨[],0,1,trivial,rfl,by simp [size],Nat.zero_le _⟩

def Known (s : Pool K p d) (x : K) := s.card < d → eval p s.cols x = 0

structure Grows (s t : Pool K p d) : Prop where
  count : s = t ∨ s.count < t.count
  card : s.card ≤ t.card
  known : ∀ {x}, s.Known x → t.Known x

theorem refl (s : Pool K p d) : Grows s s := ⟨Or.inl rfl,le_rfl,id⟩

theorem Grows.trans (h : Grows s u) (g : Grows u v) : Grows s v := by
  refine ⟨?_,h.card.trans g.card,fun hx => g.known (h.known hx)⟩
  rcases h.count with rfl|h₁
  · exact g.count
  rcases g.count with rfl|h₂
  · exact Or.inr h₁
  exact Or.inr (h₁.trans h₂)

theorem Grows.le (h : Grows s u) : s.count ≤ u.count := by
  rcases h.count with rfl|h
  · exact le_rfl
  exact h.le

variable [Fact p.Prime]

theorem small (s : Pool K p d) (h : s.card < d) :
    s.count ≤ Nat.log 2 d := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [s.length]
  exact (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _).trans (s.eqn.symm.le.trans h.le)

theorem count_le (s : Pool K p d) : s.count < s.card := by
  rw [s.length,s.eqn]
  exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)

def push (s : Pool K p d) (x y : K) (hd : s.card < d)
    (he : y = eval p s.cols x) (hy : y ≠ 0) : Pool K p d :=
  ⟨(x,y)::s.cols,s.count+1,p*s.card,⟨s.valid,he,hy⟩,
    by rw [List.length_cons,s.length],by rw [size_cons,s.eqn],
    by have := s.small hd;unfold limit;omega⟩

theorem push_ok (s : Pool K p d) (x y : K) (hd : s.card < d)
    (he : y = eval p s.cols x) (hy : y ≠ 0) :
    Grows s (s.push x y hd he hy) ∧ (s.push x y hd he hy).Known x := by
  subst y
  refine ⟨⟨Or.inr (Nat.lt_succ_self _),Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos,
    fun hx _ => grow _ (hx hd) _⟩,fun _ => here hy⟩

variable [DecidableEq K]

def insert (s : Pool K p d) (x : K) : Run (Pool K p d) :=
  if hd : s.card < d then
    let r := test p x s.cols
    let y := if he : r.val = 0 then s else s.push x r.val hd (test_ok p x s.cols).val he
    ⟨y,r.work+48,r.peak⟩
  else .step s 12

theorem insert_ok (hp : p < d) (s : Pool K p d) (x : K) :
    Post (s.insert x) (128*limit d^2) 0 (fun v => Grows s v ∧ v.Known x) := by
  have hc : 1 ≤ limit d^2 := by change 0 < _; unfold limit; positivity
  rw [insert]
  split
  · rename_i hd
    have h := test_ok p x s.cols
    have hu := test_cost (B:=s.cols) (x:=x) hp (s.length ▸ s.bound)
    refine ⟨?_,by dsimp only;omega,h.peak⟩
    dsimp only
    split
    · next he => exact ⟨s.refl,fun _ => h.val.symm.trans he⟩
    · next he => exact s.push_ok x _ hd h.val he
  next hd =>
    exact ⟨⟨s.refl,fun h => (hd h).elim⟩,by change 12 ≤ _;omega,le_rfl⟩

end Pool

end Rank2.OnlineExtension.Span
