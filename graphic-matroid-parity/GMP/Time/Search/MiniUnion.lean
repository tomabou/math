import GMP.Time.Search.MiniPick

/-!
# Merging two components in one little graph
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

def bridge (x y : ℕ) := orR (dot x y) (dot y x)

def joinR (E : Rel) (x y : ℕ) : Rel :=
  fun i j => E i j ∨ E i x ∧ E y j ∨ E i y ∧ E x j

def weld (z : Kit × ℕ × ℕ × ℕ) : Run ℕ :=
  let t := z.1
  let e := z.2.1
  Cost.bind (unit (t,z.2.2)) fun a =>
  Cost.bind (reverse (t,a)) fun b =>
  Cost.bind (either (t,a,b)) fun c =>
  Cost.bind (times (t,e,c)) fun p =>
  Cost.bind (times (t,p,e)) fun q =>
  either (t,e,q)

theorem weld_expr : Expr Bit weld := by
  certify_cost [unit_expr,reverse_expr,either_expr,times_expr]
theorem weld_cost (z : Kit × ℕ × ℕ × ℕ) : (weld z).2 = 41 := rfl

variable {k a x y : ℕ} {E : Rel} {t : Kit}

theorem Kit.Valid.weld (v : Kit.Valid k t) (e : Represents k a E) (hx : x < k) (hy : y < k) :
    Represents k (Mini.weld (t,a,x,y)).1 (joinR E x y) := by
  have p := v.unit hx hy
  have b := v.either p (v.reverse p)
  apply (v.either e (v.times (v.times e b) e)).congr
  intro i _ j _
  apply or_congr_right
  constructor
  · rintro ⟨u,_,⟨w,_,h,q⟩,r⟩
    rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨h,r⟩
    exact .inr ⟨h,r⟩
  rintro (⟨h,r⟩|⟨h,r⟩)
  · exact ⟨y,hy,⟨x,hx,h,.inl ⟨rfl,rfl⟩⟩,r⟩
  exact ⟨x,hx,⟨y,hy,h,.inr ⟨rfl,rfl⟩⟩,r⟩

theorem joinR.equiv (v : Equivalence E) (x y : ℕ) : Equivalence (joinR E x y) := by
  constructor
  · exact fun i => .inl (v.refl _)
  · intro i j h
    rcases h with h|⟨i',j'⟩|⟨i',j'⟩
    · exact .inl (v.symm h)
    · exact .inr (.inr ⟨v.symm j',v.symm i'⟩)
    exact .inr (.inl ⟨v.symm j',v.symm i'⟩)
  intro i j l p q
  rcases p with p|⟨a,b⟩|⟨a,b⟩ <;> rcases q with q|⟨c,d⟩|⟨c,d⟩
  · exact .inl (v.trans p q)
  · exact .inr (.inl ⟨v.trans p c,d⟩)
  · exact .inr (.inr ⟨v.trans p c,d⟩)
  · exact .inr (.inl ⟨a,v.trans b q⟩)
  · exact .inr (.inl ⟨a,d⟩)
  · exact .inl (v.trans a d)
  · exact .inr (.inr ⟨a,v.trans b q⟩)
  · exact .inl (v.trans a d)
  exact .inr (.inr ⟨a,d⟩)

theorem joinR.inside (E : Rel) (x y : ℕ) {B : Rel} (g : Equivalence B)
    (u : ∀ i j, E i j → B i j) (v : B x y) : ∀ i j, joinR E x y i j → B i j := by
  rintro i j (h|⟨a,b⟩|⟨a,b⟩)
  · exact u _ _ h
  · exact g.trans (u _ _ a) (g.trans v (u _ _ b))
  exact g.trans (u _ _ a) (g.trans (g.symm v) (u _ _ b))

end GMP.Search.Mini

