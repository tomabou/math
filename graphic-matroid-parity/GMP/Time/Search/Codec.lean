import GMP.Time.Search.ReadType

/-!
# Fixed-arity scalar table indices

A mixed-radix index is used only for addressing an explicitly
constructed array. Each product composes size, rank and inverse
rank algorithms by arithmetic operations on indices.
-/

namespace GMP.Search.Indexing

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

structure Codec (T : Type) where
  size : ℕ → Run ℕ
  rank : ℕ × T → Run ℕ
  unrank : ℕ × ℕ → Run T
  valid : ℕ → T → Prop
  work : ℕ
  scalar : Scalar Bit T
  sized : Expr Bit size
  ranked : Expr Bit rank
  unranked : Expr Bit unrank
  size_le : ∀ b, (size b).2 ≤ work
  rank_le : ∀ x, (rank x).2 ≤ work
  unrank_le : ∀ x, (unrank x).2 ≤ work
  pos : ∀ b, 0 < b → 0 < (size b).1
  range : ∀ b t, 0 < b → valid b t → (rank (b,t)).1 < (size b).1
  inverse : ∀ b t, 0 < b → valid b t → (unrank (b,(rank (b,t)).1)).1 = t
  legal : ∀ b j, 0 < b → j < (size b).1 → valid b (unrank (b,j)).1

namespace Codec

variable {T U : Type}

def radix : Codec ℕ where
  size := ret
  rank := fun x => ret x.2
  unrank := fun x => ret x.2
  valid b t := t < b
  work := 0
  scalar := .index
  sized := .value .index .arg
  ranked := .value .index (.snd .arg)
  unranked := .value .index (.snd .arg)
  size_le _ := le_rfl
  rank_le _ := le_rfl
  unrank_le _ := le_rfl
  pos _ h := h
  range _ _ _ h := h
  inverse _ _ _ _ := rfl
  legal _ _ _ h := h

def fixed (n : ℕ) (hn : 0 < n) : Codec ℕ where
  size := fun _ => ret n
  rank := fun x => ret x.2
  unrank := fun x => ret x.2
  valid _ t := t < n
  work := 0
  scalar := .index
  sized := .value .index (.lit .index n)
  ranked := .value .index (.snd .arg)
  unranked := .value .index (.snd .arg)
  size_le _ := le_rfl
  rank_le _ := le_rfl
  unrank_le _ := le_rfl
  pos _ _ := hn
  range _ _ _ h := h
  inverse _ _ _ _ := rfl
  legal _ _ _ h := h

def push (x : ℕ × ℕ × ℕ) :=
  Cost.bind (Cost.mul x.1 x.2.1) fun q => Cost.add q x.2.2

def pop (x : ℕ × ℕ) :=
  Cost.bind (Cost.div x.2 x.1) fun q =>
  Cost.bind (Cost.mod x.2 x.1) fun r =>
  ret (q,r)

theorem exprPush : Expr Bit push := by certify_cost
theorem exprPop : Expr Bit pop := by certify_cost

theorem push_eq (b q r : ℕ) : push (b,q,r) = (b*q+r,3) := rfl
theorem pop_eq (b i : ℕ) : pop (b,i) = ((i/b,i%b),4) := rfl

theorem push_range {b n q r : ℕ} (hq : q < n) (hr : r < b) : b*q+r < n*b := by
  have := Nat.mul_le_mul_right b hq
  rw [Nat.succ_mul,mul_comm q b] at this
  omega

theorem pop_range {b n i : ℕ} (h : i < n*b) : i/b < n ∧ i%b < b := by
  have bpos : 0 < b := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at h
  exact ⟨(Nat.div_lt_iff_lt_mul bpos).mpr h,Nat.mod_lt _ bpos⟩

theorem pop_push {b q r : ℕ} (hr : r < b) :
    (b*q+r)/b = q ∧ (b*q+r)%b = r := by
  rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt hr,add_zero,add_comm,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  trivial

variable (u : Codec T) (v : Codec U)

def productSize (b : ℕ) :=
  Cost.bind (u.size b) fun a =>
  Cost.bind (v.size b) fun c => Cost.mul a c

def productRank (x : ℕ × T × U) :=
  Cost.bind (v.size x.1) fun c =>
  Cost.bind (u.rank (x.1,x.2.1)) fun q =>
  Cost.bind (v.rank (x.1,x.2.2)) fun r =>
  push (c,q,r)

def productUnrank (x : ℕ × ℕ) :=
  Cost.bind (v.size x.1) fun c =>
  Cost.bind (pop (c,x.2)) fun a =>
  Cost.bind (u.unrank (x.1,a.1)) fun t =>
  Cost.bind (v.unrank (x.1,a.2)) fun w =>
  ret (t,w)

theorem productSize_expr : Expr Bit (productSize u v) := by
  unfold productSize
  certify_cost [u.sized,v.sized]

theorem productRank_expr : Expr Bit (productRank u v) := by
  unfold productRank
  certify_cost [v.sized,u.ranked,v.ranked,exprPush]

theorem productUnrank_expr : Expr Bit (productUnrank u v) := by
  unfold productUnrank
  apply letExpr
  · certify_cost [v.sized]
  apply letExpr
  · certify_cost [exprPop]
  apply letExpr
  · certify_cost [u.unranked]
  apply letExpr
  · certify_cost [v.unranked]
  exact .value (.pair u.scalar v.scalar) (.pair (.snd (.fst .arg)) (.snd .arg))

def productWork := u.work + 2*v.work + 8

def product : Codec (T × U) where
  size := productSize u v
  rank := productRank u v
  unrank := productUnrank u v
  valid b x := u.valid b x.1 ∧ v.valid b x.2
  work := productWork u v
  scalar := .pair u.scalar v.scalar
  sized := productSize_expr u v
  ranked := productRank_expr u v
  unranked := productUnrank_expr u v
  size_le := by
    intro b
    have := u.size_le b
    have := v.size_le b
    simp only [productSize,Cost.bind,Cost.mul,productWork]
    omega
  rank_le := by
    rintro ⟨b,t,w⟩
    have := v.size_le b
    have := u.rank_le (b,t)
    have := v.rank_le (b,w)
    simp only [productRank,Cost.bind,push_eq,productWork]
    omega
  unrank_le := by
    rintro ⟨b,i⟩
    have := v.size_le b
    have := u.unrank_le (b,i/(v.size b).1)
    have := v.unrank_le (b,i%(v.size b).1)
    simp only [productUnrank,Cost.bind,pop_eq,ret,productWork]
    omega
  pos b h := Nat.mul_pos (u.pos b h) (v.pos b h)
  range b x h good := push_range (u.range b _ h good.1) (v.range b _ h good.2)
  inverse := by
    rintro b ⟨t,w⟩ h ⟨a,d⟩
    obtain ⟨q,r⟩ := pop_push (q := (u.rank (b,t)).1) (v.range b w h d)
    simp only [productRank,productUnrank,Cost.bind,ret,push_eq,pop_eq,q,r,
      u.inverse b t h a,v.inverse b w h d]
  legal b i h bound := by
    obtain ⟨q,r⟩ := pop_range (n := (u.size b).1) (b := (v.size b).1) bound
    exact ⟨u.legal b _ h q,v.legal b _ h r⟩

end Codec
end GMP.Search.Indexing

