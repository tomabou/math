import GMP.Time.Search.MiniPick

/-!
# Testing and moving selected rows
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

def square (P : ℕ → Prop) : Rel := fun i j => i = j ∧ P i
def column (P : ℕ → Prop) (x : ℕ) : Rel := fun i j => P i ∧ j = x
def mask (z : Kit × ℕ) : Run ℕ :=
  Cost.bind (reverse z) fun r =>
  Cost.bind (times (z.1,z.2,r)) fun p =>
  Cost.bind (diag z.1) fun id =>
  both (z.1,id,p)

def before (z : Request) :=
  Cost.bind (unit z) fun u =>
  Cost.bind (strict z.1) fun a =>
  times (z.1,a,u)

def lower (z : Kit × ℕ) :=
  Cost.bind (before (z.1,z.2,z.2)) fun p => mask (z.1,p)

def selectRank (z : Request) :=
  Cost.bind (unit (z.1,z.2.2,z.2.2)) fun a =>
  Cost.bind (times (z.1,a,z.2.1)) fun w => pick (z.1,w)

theorem mask_expr : Expr Bit mask := by certify_cost [reverse_expr,times_expr,diag_expr,both_expr]
theorem before_expr : Expr Bit before := by certify_cost [unit_expr,strict_expr,times_expr]
theorem lower_expr : Expr Bit lower := by certify_cost [before_expr,mask_expr]
theorem selectRank_expr : Expr Bit selectRank := by certify_cost [unit_expr,times_expr,pick_expr]

theorem mask_cost (z : Kit × ℕ) : (mask z).2 = 27 := rfl
theorem before_cost (z : Request) : (before z).2 = 20 := rfl
theorem lower_cost (z : Kit × ℕ) : (lower z).2 = 48 := rfl
theorem selectRank_cost (z : Request) : (selectRank z).2 = 29 := rfl

namespace Kit.Valid

variable {k i j a b : ℕ} {P : ℕ → Prop} {R : Rel} {t : Kit} (v : Kit.Valid k t)
include v

theorem mask (ha : Represents k a R) :
    Represents k (Mini.mask (t,a)).1 (square fun i => ∃ j < k, R i j) := by
  apply (v.both v.diag (v.times ha (v.reverse ha))).congr
  intro i _ j _
  unfold andR idem square chain tr
  exact and_congr_right fun e => by subst j; simp

theorem before (hi : i < k) (hj : j < k) :
    Represents k (Mini.before (t,i,j)).1 (column (· < i) j) := by
  apply (v.times v.strict (v.unit hi hj)).congr
  intro x _ y _
  constructor
  · rintro ⟨u,_,lt,rfl,rfl⟩
    exact ⟨lt,rfl⟩
  exact fun q => ⟨i,hi,q.1,rfl,q.2⟩

theorem lower (hi : i < k) : Represents k (Mini.lower (t,i)).1 (square (· < i)) := by
  apply (v.mask (v.before hi hi)).congr
  intro x _ y _
  unfold square column
  exact and_congr_right fun _ => ⟨fun ⟨_,_,lt,_⟩ => lt,fun lt => ⟨_,hi,lt,rfl⟩⟩

theorem selectRank (p : Represents k a R) (hi : i < k) :
    Picks k (fun x y => x = i ∧ R i y) (Mini.selectRank (t,a,i)).1 := by
  apply (v.pick (v.times (v.unit hi hi) p)).congr
  intro x _ y _
  constructor
  · rintro ⟨u,_,⟨rfl,rfl⟩,r⟩
    exact ⟨rfl,r⟩
  exact fun q => ⟨i,hi,⟨q.1,rfl⟩,q.2⟩

end Kit.Valid

end GMP.Search.Mini

