import Rank2.Large.Order
import Rank2.Large.PutMask
import Rank2.Large.Scheme
import Rank2.Pencil

/-! The numerical tests use the column sets obtained by merging up to
three partial colour classes. The first class must also lie in two
specified cuts. This scan builds all five masks, collects the merged
list without duplicates, and charges both steps. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Batch.ClaimIndex
open Run Code Flow Finset

variable {I K : Type} [Fintype I] [Online.Address I] [DecidableEq I] [Field K] [DecidableEq K]
    {A : Wire} {m N w H G : ℕ}

structure Masks (I : Type) where
  source : Finset I
  left : Finset I
  right : Finset I
  mid : Finset I
  extra : Finset I

def selected (u : Masks I) := u.source ∩ (u.left ∩ u.right) ∪ u.mid ∪ u.extra

abbrev Pack (I : Type) := Both (PutMask.Map I) (Both (PutMask.Map I)
  (Both (PutMask.Map I) (Both (PutMask.Map I) (PutMask.Map I))))

def emit (u : Masks I) : Code A (Pack I) :=
  .pair (PutMask.buildSet u.source) (.pair (PutMask.buildSet u.left)
    (.pair (PutMask.buildSet u.right) (.pair (PutMask.buildSet u.mid) (PutMask.buildSet u.extra))))

def table (u : Masks I) := (PutMask.bits u.source,PutMask.bits u.left,
  PutMask.bits u.right,PutMask.bits u.mid,PutMask.bits u.extra)

theorem emit_ok (u : Masks I) (h : K → ℕ) (x : A K) :
    Meets ((emit u).run h x) (table u) (Fintype.card I*30) 0 := by
  have hh := pair_meets (PutMask.buildSet_ok u.source h x) (pair_meets (PutMask.buildSet_ok u.left h x)
    (pair_meets (PutMask.buildSet_ok u.right h x)
      (pair_meets (PutMask.buildSet_ok u.mid h x) (PutMask.buildSet_ok u.extra h x))))
  exact hh.weaken (by omega) le_rfl

def either (a b : Code A Flag) : Code A Flag :=
  Tests.neg (Tests.both (Tests.neg a) (Tests.neg b))

theorem either_ok {h : K → ℕ} {x : A K} {a b : Code A Flag} {w t : ℕ} {P Q : Prop}
    (ha : Tests a h x P w 0) (hb : Tests b h x Q t 0) :
    Tests (either a b) h x (P ∨ Q) (w+t+8) 0 :=
  ((ha.not.and hb.not).not.iff (by tauto)).weaken (by omega) le_rfl

def take (i : I) : Code (Pack I) Flag :=
  let x : Code (Pack I) _ := .snd
  let y : Code (Pack I) _ := .seq x .snd
  let z : Code (Pack I) _ := .seq y .snd
  either (either (Tests.both (.atIdx .fst i)
    (Tests.both (.atIdx (.seq x .fst) i) (.atIdx (.seq y .fst) i))) (.atIdx (.seq z .fst) i))
    (.atIdx (.seq z .snd) i)

omit [Online.Address I] in
theorem take_ok (u : Masks I) (h : K → ℕ) (i : I) :
    Tests (take i) h (table u) (i ∈ selected u) 30 0 := by
  let x : Code (Pack I) _ := .snd
  let y : Code (Pack I) _ := .seq x .snd
  let z : Code (Pack I) _ := .seq y .snd
  have h₁ : Meets ((Code.fst : Code (Pack I) _).run h (table u))
      (PutMask.bits u.source) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((x.seq .fst).run h (table u))
      (PutMask.bits u.left) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₃ : Meets ((y.seq .fst).run h (table u))
      (PutMask.bits u.right) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₄ : Meets ((z.seq .fst).run h (table u))
      (PutMask.bits u.mid) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₅ : Meets ((z.seq .snd).run h (table u))
      (PutMask.bits u.extra) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht := (PutMask.read_ok h₁ i).and ((PutMask.read_ok h₂ i).and (PutMask.read_ok h₃ i))
  exact (either_ok (either_ok ht (PutMask.read_ok h₄ i)) (PutMask.read_ok h₅ i)).iff
    (by simp only [selected,mem_union,mem_inter])

def select (u : Masks I) : Flow A A (Finset I) :=
  ((collectAll take).map List.toFinset).runOn (emit u)

theorem select_ok (u : Masks I) (h : K → ℕ) (x : A K) :
    Holds (select u) h x x (selected u) (Fintype.card I*62) 0 := by
  have hm := ((collectAll_spec (take_ok u h)).map List.toFinset).runOn (emit_ok u h x)
  rw [orderedPart_finset] at hm
  exact hm.weaken (by omega) le_rfl

theorem panel_ok (k : Scheme N w H G) (hm : Fintype.card (Line m) ≤ N)
    (u : Masks (Line m)) (h : K → ℕ) (x : A K) :
    Holds (select u) h x x (selected u) (3*w) 0 := by
  refine (select_ok u h x).weaken ?_ le_rfl
  have ha := k.area
  rw [line_size] at hm ⊢
  by_cases hh : 2 ≤ N
  · have hn := Nat.mul_le_mul_left N hh
    omega
  · omega

end Rank2.Large.Batch.ClaimIndex
