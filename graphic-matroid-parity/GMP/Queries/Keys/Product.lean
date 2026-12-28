import GMP.Queries.Keys.Interface

/-!
# Conjunction of two searches

Use quotient and remainder to enumerate pairs of tags. A key contains
two separately stored coordinates. No arithmetic is done on a key pair.
-/

namespace GMP.Queries.Keys

open GMP.Cost GMP.Structures

variable {X Y : Type} {k l : Format} {m n : ℕ → Run ℕ}
  {L : Side X k} {R : Side X l} {a b : ℕ → ℕ}

def multiply (m n : ℕ → Run ℕ) (h : ℕ) : Run ℕ :=
  Cost.bind (m h) fun i =>
  Cost.bind (n h) fun j => Cost.mul i j

def cross (n : ℕ → Run ℕ) (L : Side X k) (R : Side X l) : Side X (.pair k l) :=
  fun z =>
  Cost.bind (n z.1.1) fun count =>
  Cost.bind (Cost.div z.1.2 count) fun i =>
  Cost.bind (Cost.mod z.1.2 count) fun j =>
  Cost.bind (L ((z.1.1,i),z.2)) fun u =>
  Cost.bind (R ((z.1.1,j),z.2)) fun v =>
  Cost.bind (conj u.1 v.1) fun ok =>
  ret (ok,u.2,v.2)

def Test.and (A B : Test X Y) : Test X Y :=
  ⟨.pair A.kind B.kind,multiply A.count B.count,
    cross B.count A.row B.row,cross B.count A.point B.point⟩

theorem split_bound {i p q : ℕ} (hi : i < p*q) : i/q < p ∧ i%q < q := by
  have hq : 0 < q := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
  exact ⟨(Nat.div_lt_iff_lt_mul hq).mpr hi,Nat.mod_lt _ hq⟩

def rate (a b : ℕ → ℕ) (h : ℕ) := a h*b h + a h + 2*b h + 12

theorem cross_checked (x : Scalar Bit X) (hn : Checked Bit n)
    (h₁ : Checked Bit L) (h₂ : Checked Bit R) : Checked Bit (cross n L R) := by
  have s := k.scalar
  have t := l.scalar
  change Checked Bit (cross n L R)
  certify_cost

theorem Bounded.cross (x : Scalar Bit X) (hn : Checked Bit n) (bn : ∀ h, (n h).2 ≤ b h)
    (u : Bounded L m a) (v : Bounded R n b) :
    Bounded (Keys.cross n L R) (multiply m n) (rate a b) := by
  refine ⟨cross_checked x hn u.checked v.checked,?_⟩
  intro h i hi z
  have e := split_bound (show i < (m h).1*(n h).1 from hi)
  have p := u.work _ _ e.1 z
  have q := v.work _ _ e.2 z
  refine ⟨⟨p.1,q.1⟩,?_⟩
  have bnd := bn h
  simp only [Keys.cross,Cost.bind,Cost.div,Cost.mod,conj,ret,rate]
  omega

theorem Test.Small.and {A B : Test X Y} (u : A.Small) (v : B.Small)
    (x : Scalar Bit X) (y : Scalar Bit Y) : (A.and B).Small := by
  obtain ⟨a,h⟩ := u
  obtain ⟨b,k⟩ := v
  refine ⟨rate a b,?_,?_,?_,h.left.cross x k.checked (fun i => (k.number i).2) k.left,
    h.right.cross y k.checked (fun i => (k.number i).2) k.right⟩
  · exact (((h.poly.mul k.poly).add h.poly).add ((Poly.const 2).mul k.poly)).add (.const 12)
  · change Checked Bit (multiply A.count B.count)
    certify_cost [h.checked,k.checked]
  intro i
  have bu := h.number i
  have bv := k.number i
  have eq := Nat.mul_le_mul bu.1 bv.1
  simp only [Test.and,multiply,Cost.bind,Cost.mul,rate]
  omega

theorem agree_cross {L' : Side Y k} {R' : Side Y l} {h i : ℕ} {x : X} {y : Y} :
    Agree (cross n L R ((h,i),x)).1 (cross n L' R' ((h,i),y)).1 ↔
      Agree (L ((h,i/(n h).1),x)).1 (L' ((h,i/(n h).1),y)).1 ∧
      Agree (R ((h,i%(n h).1),x)).1 (R' ((h,i%(n h).1),y)).1 := by
  simp only [cross,Cost.bind,Cost.div,Cost.mod,conj,ret,Agree,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d⟩,e⟩
    exact ⟨⟨a,c,(Prod.mk.inj e).1⟩,⟨b,d,(Prod.mk.inj e).2⟩⟩
  · rintro ⟨⟨a,c,e⟩,⟨b,d,f⟩⟩
    exact ⟨⟨a,b⟩,⟨c,d⟩,Prod.ext e f⟩

theorem Test.hit_and (A B : Test X Y) (h : ℕ) (x : X) (y : Y) :
    (A.and B).Hit h x y ↔ A.Hit h x y ∧ B.Hit h x y := by
  simp only [Hit,Test.and,multiply,Cost.bind,Cost.mul,agree_cross]
  constructor
  · rintro ⟨i,hi,r,s⟩
    have k := split_bound hi
    exact ⟨⟨_,k.1,r⟩,⟨_,k.2,s⟩⟩
  · rintro ⟨⟨i,hi,k⟩,⟨j,hj,t⟩⟩
    have b : 0 < (B.count h).1 := Nat.zero_lt_of_lt hj
    refine ⟨j+(B.count h).1*i,?_,?_⟩
    · rw [Nat.mul_comm _ i]
      have k := Nat.mul_le_mul_right (B.count h).1 hi
      rw [Nat.succ_mul] at k
      omega
    rw [Nat.add_mul_div_left _ _ b,Nat.div_eq_of_lt hj,Nat.zero_add,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hj]
    exact ⟨k,t⟩

end GMP.Queries.Keys
