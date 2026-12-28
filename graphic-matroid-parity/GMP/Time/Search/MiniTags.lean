import GMP.Time.Search.MiniCompose

/-!
# One row of attributes per terminal
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Attribute (E : Type) := E → ℕ → Prop

def tableRows {E : Type} (n : ℕ) (z : Entries E) (F : Attribute E) : Rel :=
  fun i j => i < n ∧ F (z i) j

def shares {E : Type} (F G : Attribute E) : Predicate E :=
  fun x y => ∃ j, F x j ∧ G y j

structure Tags (E : Type) (P : Allows E) (F : Attribute E) where
  row : E → Run ℕ
  check : Expr Bit row
  cost : ℕ
  price : ∀ e, (row e).2 ≤ cost
  size : ∀ {k e}, P k e → ∀ j, F e j → j < k
  spec : ∀ {k e}, P k e → Represents k (row e).1 (fun i j => i=0 ∧ F e j)

def addRow (z : Edit) : Run ℕ :=
  let t := z.1
  Cost.bind (unit (t,z.2.2.1,0)) fun a =>
  Cost.bind (times (t,a,z.2.2.2)) fun b =>
  either (t,z.2.1,b)

theorem addRow_expr : Expr Bit addRow := by certify_cost [unit_expr,times_expr,either_expr]
theorem addRow_cost (z : Edit) : (addRow z).2 = 20 := rfl

variable {E : Type} {P : Allows E} {F G : Attribute E} {t : Kit}
    {k n a b : ℕ} {e : E} {z : Entries E}

theorem Tags.addRow (u : Tags E P F) (v : Kit.Valid k t)
    (g : Represents k a (tableRows n z F)) (hn : n < k) (p : P k e) :
    Represents k (Mini.addRow (t,a,n,(u.row e).1)).1 (tableRows (n+1) (entered z n e) F) := by
  have h0 : 0 < k := by omega
  apply (v.either g (v.times (v.unit hn h0) (u.spec p))).congr
  intro i _ j _
  constructor
  · rintro (⟨lt,m⟩ | ⟨w,_,⟨eq,_⟩,_,m⟩)
    · exact ⟨Nat.lt_succ_of_lt lt,by rw [entered,ite_eq_right lt.ne]; exact m⟩
    exact ⟨by omega,by rw [entered,ite_eq_left eq]; exact m⟩
  rintro ⟨lt,h⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with a|eq
  · rw [entered,ite_eq_right a.ne] at h
    exact .inl ⟨a,h⟩
  rw [entered,ite_eq_left eq] at h
  exact .inr ⟨0,h0,⟨eq,rfl⟩,rfl,h⟩

theorem Tags.join (u : Tags E P F) (v : Kit.Valid k t)
    (g : Represents k a (tableRows n z F)) (h : Represents k b (tableRows n z G))
    (valid : ∀ i < n, P k (z i)) :
    Represents k (times (t,a,(reverse (t,b)).1)).1 (relate (shares F G) n z) := by
  apply (v.times g (v.reverse h)).congr
  intro i _ j _
  constructor
  · rintro ⟨w,_,⟨hi,x⟩,hj,y⟩
    exact ⟨hi,hj,w,x,y⟩
  rintro ⟨hi,hj,w,x,y⟩
  exact ⟨w,u.size (valid _ hi) _ x,⟨hi,x⟩,hj,y⟩

end GMP.Search.Mini

