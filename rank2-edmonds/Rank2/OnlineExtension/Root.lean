import Rank2.OnlineExtension.Tower

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExtension.Span
open Online
open UniformDense (Post)
variable {d m n p e q a b c i j k u v r w N : ℕ}
variable {K : Type} [Field K] {x y z : K} {B : List (K × K)}

/-- Columns are stored newest first. Each consists of a generator
and its nonzero image under the old additive test. -/
def eval (p : ℕ) : List (K × K) → K → K
  | [], x => x
  | (_,t)::l,x =>
    let y := eval p l x / t
    y^p-y

def digits (p : ℕ) : List (K × K) → ℕ → K
  | [], _ => 0
  | (b,_)::l,n => ((n%p:ℕ):K)*b + digits p l (n/p)

def Valid (p : ℕ) : List (K × K) → Prop
  | [] => True
  | (b,t)::l => Valid p l ∧ t = eval p l b ∧ t ≠ 0

def size (p : ℕ) (B : List (K × K)) := p^B.length

omit [Field K] in
theorem size_cons (b t : K) : size p ((b,t)::B) = p*size p B := by
  simp [size,pow_succ']

variable [Fact p.Prime] [CharP K p]

omit [CharP K p] in
theorem zero (p : ℕ) [Fact p.Prime] (B : List (K × K)) : eval p B 0 = 0 := by
  induction B with
  | nil => rfl
  | cons h l ih =>
    obtain ⟨b,t⟩ := h
    simp [eval,ih,zero_pow (Fact.out : p.Prime).ne_zero]

theorem roots : x^p=x ↔ ∃ i : ℕ, i < p ∧ (i:K) = x := by
  rw [← Subfield.mem_bot_iff_pow_eq_self K p,← ZMod.fieldRange_castHom_eq_bot p]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.val,ZMod.val_lt a,ZMod.natCast_val a⟩
  rintro ⟨a,_,rfl⟩
  exact ⟨(a:ZMod p),map_natCast _ _⟩

theorem add (B : List (K × K)) (x y : K) :
    eval p B (x+y) = eval p B x + eval p B y := by
  induction B with
  | nil => rfl
  | cons h l ih =>
    obtain ⟨b,t⟩ := h
    simp only [eval,ih,add_div,add_pow_char]
    ring

theorem scale (B : List (K × K)) (i : ℕ) (x : K) :
    eval p B ((i:K)*x) = (i:K)*eval p B x := by
  induction i with
  | zero => simp [zero]
  | succ i hi => simp only [Nat.cast_succ,add_mul,one_mul,add,hi]

theorem neg (B : List (K × K)) (x : K) :
    eval p B (-x) = -eval p B x := by
  apply eq_neg_of_add_eq_zero_left
  rw [←add,neg_add_cancel,zero]

theorem sub (B : List (K × K)) (x y : K) :
    eval p B (x-y) = eval p B x - eval p B y := by
  rw [sub_eq_add_neg,add,neg,sub_eq_add_neg]

omit [CharP K p] in
theorem grow (t : K) (h : eval p B x = 0) (y : K) :
    eval p ((y,t)::B) x = 0 := by
  simp [eval,h,zero_pow (Fact.out : p.Prime).ne_zero]

omit [Fact p.Prime] [CharP K p] in
theorem here (ht : eval p B y ≠ 0) :
    eval p ((y,eval p B y)::B) y = 0 := by
  simp [eval,div_self ht]

end Rank2.OnlineExtension.Span
