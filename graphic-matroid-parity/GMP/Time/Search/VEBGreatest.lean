import GMP.Time.Search.VEBRebuild

/-!
# Predecessors from a single lower digit or a single earlier cluster
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

def Has (S : Set ℕ) (x : ℕ) : Prop := ∃ y ∈ S, y ≤ x

def Earlier (S : Set ℕ) (x : ℕ) : Prop := ∃ y ∈ S, y < x

structure Best (S : Set ℕ) (x y : ℕ) : Prop where
  mem : y ∈ S
  le : y ≤ x
  last : ∀ z ∈ S, z ≤ x → z ≤ y

variable {S : Set ℕ} {p h u x y z b i : ℕ} {a : ℕ → ℕ}

theorem Head.has (v : Head a p u S) : Has S x ↔ 0 < a p ∧ a p ≤ x+1 := by
  constructor
  · rintro ⟨y,hy,le⟩
    have := v.encloses y hy
    omega
  rintro ⟨pos,lt⟩
  exact ⟨_,v.low pos.ne',by omega⟩

theorem Head.earlier (v : Head a p u S) : Earlier S x ↔ 0 < a p ∧ a p ≤ x := by
  constructor
  · rintro ⟨y,hy,le⟩
    have := v.encloses y hy
    omega
  rintro ⟨pos,lt⟩
  exact ⟨_,v.low pos.ne',by omega⟩

theorem Head.bestMax (v : Head a p u S) (e : Has S x) (le : a (p+1) ≤ x+1) :
    Best S x (a (p+1)-1) := by
  obtain ⟨z,hz,_⟩ := e
  have := v.encloses z hz
  exact ⟨v.high (by omega),by omega,fun y hy _ => by have := v.encloses y hy; omega⟩

theorem Head.bestMin (v : Head a p 2 S) (e : Has S x) (lt : x+1 < a (p+1)) :
    Best S x (a p-1) := by
  have pos := v.has.mp e
  have two := v.range _ (v.high (by omega))
  exact ⟨v.low pos.1.ne',by omega,fun z _ h => by omega⟩

theorem Earlier.pre (h : Earlier S x) : Has S (x-1) := by
  obtain ⟨z,mem,lt⟩ := h
  exact ⟨z,mem,by omega⟩

theorem Earlier.pos (h : Earlier S x) : 0 < x := by
  obtain ⟨z,_,lt⟩ := h
  omega

theorem Best.localize (hb : 0 < b) (v : Best (bucket b S (x/b)) (x%b) y) :
    Best S x (b*(x/b)+y) := by
  have eq := Nat.div_add_mod x b
  refine ⟨v.mem.2,by have := v.le; omega,?_⟩
  intro z hz le
  have he := Nat.div_add_mod z b
  rcases split_le hb le with lt|⟨same,rem⟩
  · have := Nat.mul_le_mul_left b lt
    rw [Nat.mul_succ] at this
    have := Nat.mod_lt z hb
    omega
  have m := containing hb hz
  rw [same] at he m
  have := v.last _ m rem
  omega

theorem earlier_of_no_local (hb : 0 < b) (out : ¬ Has (bucket b S (x/b)) (x%b))
    (m : z ∈ S) (le : z ≤ x) : z/b < x/b := by
  rcases split_le hb le with lt|⟨eq,rem⟩
  · exact lt
  exact (out ⟨_,eq ▸ containing hb m,rem⟩).elim

theorem Best.from_summary (hb : 0 < b) (out : ¬ Has (bucket b S (x/b)) (x%b))
    (early : Earlier (summary b S) (x/b)) (v : Best (summary b S) (x/b-1) i)
    (g : Head a p b (bucket b S i)) :
    Best S x (b*i+(a (p+1)-1)) := by
  have vlt : i < x/b := by have := v.le; have := early.pos; omega
  obtain ⟨j,hj⟩ := v.mem
  have pos := g.encloses _ hj
  have top := g.high (by omega)
  refine ⟨top.2,(cross vlt top.1).le,?_⟩
  intro z hz le
  have here := containing hb hz
  have last := v.last _ ⟨_,here⟩ (Nat.le_sub_one_of_lt (earlier_of_no_local hb out hz le))
  have eq := Nat.div_add_mod z b
  rcases last.lt_or_eq with lt|same
  · have := Nat.mul_le_mul_left b lt
    rw [Nat.mul_succ] at this
    have := Nat.mod_lt z hb
    omega
  rw [same] at here eq
  have := g.encloses _ here
  omega

theorem Best.uncut (_v : Head a p u S) (r : Best (cut S (a p)) x y) : Best S x y := by
  refine ⟨r.mem.1,r.le,?_⟩
  intro z hz le
  rcases lt_or_ge (a p) (z+1) with lt|ge
  · exact r.last _ ⟨hz,lt⟩ le
  have := r.mem.2
  omega

theorem Head.fallback (v : Head a p u S) (e : Has S x) (hb : 0 < b)
    (out : ¬ Has (bucket b (cut S (a p)) (x/b)) (x%b))
    (none : ¬ Earlier (summary b (cut S (a p))) (x/b)) :
    Best S x (a p-1) := by
  have pos := v.has.mp e
  refine ⟨v.low pos.1.ne',by omega,?_⟩
  intro z hz le
  by_contra! bad
  have m : z ∈ cut S (a p) := ⟨hz,by omega⟩
  exact none ⟨_,⟨_,containing hb m⟩,earlier_of_no_local hb out m le⟩

end GMP.Search.VEB

