import GMP.Queries.Classes.Listener

/-!
# Choosing exactly the complementary channels
-/

namespace GMP.Queries.Classes

open GMP.Cost GMP.Structures.Mutations Keys.Index
open Anchor (Item)
open Keys (Bit)

/-- Doubled width, rectangle number, optional physical name. -/
abbrev Query := ℕ × ℕ × Ban

def request (b k : ℕ) (z : Ban) : Query := (2*b,k,z)

def test (x : ℕ × Query) : Run (Bool × ℕ) :=
  Cost.bind (Cost.div x.1 2) fun i =>
  Cost.bind (Cost.mod x.1 2) fun a =>
  Cost.bind (digit (x.2.2.2.2,i)) fun b =>
  Cost.bind (Cost.eq a b) fun matchBit =>
  Cost.bind (Cost.conj x.2.2.2.1 matchBit) fun off =>
  Cost.bind (Cost.neg off) fun on =>
  Cost.bind (Cost.mul x.2.2.1 x.2.1) fun p =>
  Cost.bind (Cost.add p x.1) fun id => ret (on,id)

theorem test_checked : Checked Bit test := by certify_cost [digit_checked]

theorem test_spec (b k j : ℕ) (z : Ban) :
    (test (j,request b k z)).1.2 = k*(2*b)+j ∧
    ((test (j,request b k z)).1.1 = true ↔ accepts z j) ∧
    (test (j,request b k z)).2 = 22+4*(j/2/2) := by
  simp only [test,request,Cost.bind,Cost.mod,Cost.div,digit_eq,Cost.eq,Cost.conj,Cost.neg,
    Cost.mul,Cost.add,ret,accepts]
  refine ⟨True.intro,?_,by omega⟩
  cases z.1 <;> simp

variable {R : Type} {b k i j : ℕ} {g : Table R} {v : Multiset (Row ℕ)}
  {z : Ban} {f : R → Bit} {u : Maybe (Item R)}

def Answers (g : Table R) (v : Multiset (Row ℕ)) (k : ℕ) (z : Ban)
    (f : R → Bit) (r : R) :=
  ∃ x ∈ v, (g x.1).1 = k ∧ allowed z x.2 ∧
    (r = (g x.1).2.1 ∨ r = (g x.1).2.2) ∧ f r ≠ 0

def Goal (b : ℕ) (g : Table R) (v : Multiset (Row ℕ)) (k j : ℕ) (f : R → Bit) (r : R) :=
  (k*(2*b)+j,r) ∈ (stock b g v).map Prod.snd ∧ f r ≠ 0

theorem answers_iff (ρ : Bool) (pos : 0 < b/2) (small : ∀ x ∈ v, x.2 < 2^(b/2))
    (ban : z.2 < 2^(b/2)) (r : R) : Answers g v k z f r ↔
    ∃ j < 2*b, accepts z j ∧ Goal b g v k j (gate ρ j f) r := by
  constructor
  · rintro ⟨x,hx,h,a,q,nonzero⟩
    obtain ⟨i,hi,e,role⟩ := accepts_some ρ pos (small x hx) ban a
    exact ⟨_,offset_lt _ hi,e,stock_item.mpr ⟨x,hx,i,hi,by simp [number,h],q⟩,by simpa [gate,role] using nonzero⟩
  · rintro ⟨j,hj,acc,mem,nonzero⟩
    obtain ⟨x,hx,i,hi,eq,q⟩ := stock_item.mp mem
    obtain ⟨c,rfl⟩ := addr_unique hj (offset_lt x.2 hi) eq
    have nz : f r ≠ 0 := by intro e; simp [gate,e] at nonzero
    exact ⟨x,hx,c.symm,accepts_sound acc,q,nz⟩

theorem hit_goal (e : Bridge.Hit (stock b g v) (Channels.Only (k*(2*b)+j) f) u) :
    Located (Goal b g v k j f) (u.1,u.2.2) := by
  constructor
  · intro ok
    obtain ⟨mem,nz⟩ := e.sound ok
    have eq : u.2.1 = k*(2*b)+j := by
      by_contra ne
      simp [Channels.Only,ne] at nz
    rw [Channels.Only,ite_eq_left eq] at nz
    exact ⟨by rw [← eq]; exact mem,nz⟩
  · intro r w
    apply e.complete (k*(2*b)+j,r)
    simpa [Channels.Only] using (show _ ∧ _ from And.intro w.1 w.2)

end GMP.Queries.Classes
