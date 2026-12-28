import GMP.Queries.Keys.Product

/-!
# Disjunction of two searches

Use disjoint tag intervals. Each returned key uses one of the two
types of coordinates and fixed zero entries in the unused fields.
-/

namespace GMP.Queries.Keys

open GMP.Cost GMP.Structures

variable {X Y : Type} {k l : Format} {m n : ℕ → Run ℕ}
  {L : Side X k} {R : Side X l} {a b : ℕ → ℕ}

def plus (m n : ℕ → Run ℕ) (h : ℕ) : Run ℕ :=
  Cost.bind (m h) fun i =>
  Cost.bind (n h) fun j => Cost.add i j

def union (m : ℕ → Run ℕ) (L : Side X k) (R : Side X l) : Side X (.pair k l) :=
  fun z =>
  Cost.bind (m z.1.1) fun count =>
  branch (Cost.lt z.1.2 count)
    (fun _ => Cost.bind (L z) fun u => ret (u.1,u.2,l.zero))
    (fun _ =>
      Cost.bind (Cost.sub z.1.2 count) fun j =>
      Cost.bind (R ((z.1.1,j),z.2)) fun v =>
      ret (v.1,k.zero,v.2))

def Test.or (A B : Test X Y) : Test X Y :=
  ⟨.pair A.kind B.kind,plus A.count B.count,
    union A.count A.row B.row,union A.count A.point B.point⟩

def sumRate (a b : ℕ → ℕ) (h : ℕ) := 2*a h + b h + 10

theorem union_checked (x : Scalar Bit X) (hm : Checked Bit m)
    (h₁ : Checked Bit L) (h₂ : Checked Bit R)
    (s : Scalar Bit k.Data) (t : Scalar Bit l.Data) : Checked Bit (union m L R) := by
  certify_cost

theorem union_left (L : Side X k) (R : Side X l) {h i : ℕ} (x : X) (hi : i < (m h).1) :
    union m L R ((h,i),x) =
      let u := L ((h,i),x)
      ((u.1.1,u.1.2,l.zero), (m h).2 + u.2 + 4) := by
  simp only [union,Cost.bind,Cost.lt,branch,ret,decide_eq_true hi,ite_true]
  congr 1
  omega

theorem union_right (L : Side X k) (R : Side X l) {h i : ℕ} (x : X) (hi : (m h).1 ≤ i) :
    union m L R ((h,i),x) =
      let v := R ((h,i-(m h).1),x)
      ((v.1.1,k.zero,v.1.2), (m h).2 + v.2 + 6) := by
  simp only [union,Cost.bind,Cost.lt,branch,ret,Cost.sub,decide_eq_false (Nat.not_lt.mpr hi),
    Bool.false_eq_true,ite_false]
  congr 1
  omega

theorem Bounded.union (x : Scalar Bit X) (hm : Checked Bit m) (bm : ∀ h, (m h).2 ≤ a h)
    (u : Bounded L m a) (v : Bounded R n b) :
    Bounded (Keys.union m L R) (plus m n) (sumRate a b) := by
  refine ⟨union_checked x hm u.checked v.checked k.scalar l.scalar,?_⟩
  intro h i hi z
  have bnd := bm h
  change i < (m h).1 + (n h).1 at hi
  unfold sumRate
  by_cases e : i < (m h).1
  · have p := u.work _ _ e z
    rw [union_left _ _ _ e]
    exact ⟨⟨p.1,l.within_zero _⟩,by dsimp only; omega⟩
  · have p := v.work h (i-(m h).1) (by omega) z
    rw [union_right _ _ _ (Nat.le_of_not_lt e)]
    exact ⟨⟨k.within_zero _,p.1⟩,by dsimp only; omega⟩

theorem Test.Small.or {A B : Test X Y} (u : A.Small) (v : B.Small)
    (x : Scalar Bit X) (y : Scalar Bit Y) : (A.or B).Small := by
  obtain ⟨a,h⟩ := u
  obtain ⟨b,k⟩ := v
  refine ⟨sumRate a b,?_,?_,?_,h.left.union x h.checked (fun i => (h.number i).2) k.left,
    h.right.union y h.checked (fun i => (h.number i).2) k.right⟩
  · exact (((Poly.const 2).mul h.poly).add k.poly).add (.const 10)
  · change Checked Bit (plus A.count B.count)
    certify_cost [h.checked,k.checked]
  intro i
  have bu := h.number i
  have bv := k.number i
  simp only [Test.or,plus,Cost.bind,Cost.add,sumRate]
  omega

theorem Test.hit_or (A B : Test X Y) (h : ℕ) (x : X) (y : Y) :
    (A.or B).Hit h x y ↔ A.Hit h x y ∨ B.Hit h x y := by
  simp only [Hit,Test.or,plus,Cost.bind,Cost.add]
  constructor
  · rintro ⟨i,hi,r⟩
    by_cases e : i < (A.count h).1
    · left
      rw [union_left _ _ _ e,union_left _ _ _ e] at r
      exact ⟨i,e,r.1,r.2.1,(Prod.mk.inj r.2.2).1⟩
    · right
      rw [union_right _ _ _ (Nat.le_of_not_lt e),union_right _ _ _ (Nat.le_of_not_lt e)] at r
      exact ⟨i-(A.count h).1,by omega,r.1,r.2.1,(Prod.mk.inj r.2.2).2⟩
  · rintro (⟨i,hi,r⟩|⟨i,hi,r⟩)
    · refine ⟨i,by omega,?_⟩
      rw [union_left _ _ _ hi,union_left _ _ _ hi]
      exact ⟨r.1,r.2.1,Prod.ext r.2.2 rfl⟩
    · refine ⟨(A.count h).1+i,by omega,?_⟩
      rw [union_right _ _ _ (Nat.le_add_right _ _),union_right _ _ _ (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact ⟨r.1,r.2.1,Prod.ext rfl r.2.2⟩

end GMP.Queries.Keys
