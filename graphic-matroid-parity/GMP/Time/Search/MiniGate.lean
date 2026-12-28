import GMP.Time.Search.MiniRecorder
import GMP.Time.Search.MiniLeast
import GMP.Time.Search.MiniUnion

/-!
# Restricting a contact graph to active scan positions
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Pred := ℕ → Prop

def frameR (a b : Pred) (R : Rel) : Rel := fun i j => a i ∧ b j ∧ R i j
def stampR (R : Rel) (x y : ℕ) : Rel := fun i j => R i j ∨ (i = x ∧ j = y)
def openR (a : Pred) (x : ℕ) : Pred := fun i => a i ∨ i = x
def flipR (u : Bool) (R : Rel) : Rel := if u then tr R else R

abbrev FourArgs := Kit × ℕ × ℕ × ℕ

def restrictTo (z : FourArgs) : Run ℕ :=
  Cost.bind (times (z.1,z.2.1,z.2.2.2)) fun a =>
  times (z.1,a,z.2.2.1)

def stamp (z : FourArgs) : Run ℕ :=
  Cost.bind (unit (z.1,z.2.2)) fun a => either (z.1,z.2.1,a)

def erase (z : FourArgs) : Run ℕ :=
  Cost.bind (unit (z.1,z.2.2)) fun a => exclude (z.1,z.2.1,a)

def light (z : Request) := stamp (z.1,z.2.1,z.2.2,z.2.2)

def flip (z : Kit × Bool × ℕ) : Run ℕ :=
  branch (ret z.2.1) (fun _ => reverse (z.1,z.2.2)) (fun _ => ret z.2.2)

theorem restrictTo_expr : Expr Bit restrictTo := by certify_cost [times_expr]
theorem stamp_expr : Expr Bit stamp := by certify_cost [unit_expr,either_expr]
theorem erase_expr : Expr Bit erase := by certify_cost [unit_expr,exclude_expr]
theorem light_expr : Expr Bit light := by certify_cost [stamp_expr]
theorem flip_expr : Expr Bit flip := by certify_cost [reverse_expr]

theorem restrictTo_cost (z : FourArgs) : (restrictTo z).2 = 13 := rfl
theorem stamp_cost (z : FourArgs) : (stamp z).2 = 13 := rfl
theorem erase_cost (z : FourArgs) : (erase z).2 = 13 := rfl
theorem light_cost (z : Request) : (light z).2 = 13 := rfl
theorem flip_cost (z : Kit × Bool × ℕ) : (flip z).2 ≤ 7 := by
  rcases z with ⟨t,u,a⟩
  cases u <;> simp [flip,branch,ret,reverse_cost]

namespace Kit.Valid

variable {t : Kit} {k a b r i j : ℕ} {A B : Pred} {R : Rel} (v : Kit.Valid k t)
include v

theorem restrictTo (p : Represents k a (square A)) (q : Represents k b (square B))
    (s : Represents k r R) :
    Represents k (Mini.restrictTo (t,a,b,r)).1 (frameR A B R) := by
  apply (v.times (v.times p s) q).congr
  intro x hx y hy
  constructor
  · rintro ⟨_,_,⟨_,_,⟨rfl,h⟩,w⟩,rfl,g⟩
    exact ⟨h,g,w⟩
  exact fun ⟨h,g,w⟩ => ⟨y,hy,⟨x,hx,⟨rfl,h⟩,w⟩,rfl,g⟩

theorem stamp (s : Represents k r R) (x : i < k) (y : j < k) :
    Represents k (Mini.stamp (t,r,i,j)).1 (stampR R i j) :=
  v.either s (v.unit x y)

theorem erase (s : Represents k r R) (x : i < k) (y : j < k) :
    Represents k (Mini.erase (t,r,i,j)).1 (subR R (dot i j)) :=
  v.exclude s (v.unit x y)

theorem light (p : Represents k a (square A)) (x : i < k) :
    Represents k (Mini.light (t,a,i)).1 (square (openR A i)) := by
  apply (v.stamp p x x).congr
  intro u _ w _
  unfold stampR square openR
  constructor
  · rintro (⟨rfl,h⟩|⟨rfl,rfl⟩)
    · exact ⟨rfl,.inl h⟩
    exact ⟨rfl,.inr rfl⟩
  rintro ⟨rfl,h|h⟩
  · exact .inl ⟨rfl,h⟩
  exact .inr ⟨h,h⟩

theorem flip (p : Represents k r R) (u : Bool) :
    Represents k (Mini.flip (t,u,r)).1 (flipR u R) := by
  cases u
  · exact p
  exact v.reverse p

end Kit.Valid

end GMP.Search.Mini

