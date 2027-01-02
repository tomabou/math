import NR15.Run.Compile
import NR53.PaidWhile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


/-- The relation and fee occur only in the specification. Each row is
realized by the same Code on the raw x alone. -/
abbrev Row (X Y : Type) := X → Y → ℝ → Prop

def Bill (F : Type) [Field F] [DecidableEq F] (R : Row X Y) : Prop :=
  ∃ (p : Code F X Y) (C : ℕ), ∀ {x y t}, R x y t →
    (p.run x).1 = y ∧ ((p.run x).2 : ℝ) ≤ C*t

namespace Bill
variable {P : Row X Y} {Q : Row Y Z} {R : Row X Z}

theorem paid (h : Bill F P) {a : I → X} {b : I → Y} {T : I → ℝ}
    (r : ∀ i, P (a i) (b i) (T i)) : Paid F a b T := by
  obtain ⟨p,C,v⟩ := h
  exact ⟨p,C,fun i => v (r i)⟩

theorem uniform (h : ∀ {J : Type} (a : J → X) (b : J → Y) (T : J → ℝ),
    (∀ i, P (a i) (b i) (T i)) → Paid F a b T) : Bill F P := by
  let J := {v : X × Y × ℝ // P v.1 v.2.1 v.2.2}
  obtain ⟨p,C,v⟩ := h (fun i : J => i.val.1) (fun i => i.val.2.1) (fun i => i.val.2.2)
    fun i => i.property
  exact ⟨p,C,fun {a b t} r => v ⟨(a,b,t),r⟩⟩

theorem fit (p : X → Y) (h : Fixed F p) (ok : ∀ {x y t}, P x y t → p x = y ∧ 1 ≤ t) :
    Bill F P := by
  apply uniform
  intro I a b T w
  exact (h.paid a (fun i => (ok (w i)).2)).congr (fun i => (ok (w i)).1)

theorem weaken {U : Row X Y} (h : Bill F P) (k : ℕ)
    (w : ∀ {x y t}, U x y t → ∃ d, P x y d ∧ d ≤ k*t) : Bill F U := by
  obtain ⟨p,C,m⟩ := h
  refine ⟨p,C*k,?_⟩
  intro x y t h
  obtain ⟨d,v,l⟩ := w h
  refine ⟨(m v).1,(m v).2.trans ?_⟩
  rw [Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left l (by positivity)

theorem chain (h : Bill F P) (u : Bill F Q)
    (w : ∀ {x z t}, R x z t → ∃ y, P x y t ∧ Q y z t) : Bill F R := by
  apply uniform
  intro I a b T r
  choose c m using fun i => w (r i)
  exact (h.paid (b:=c) (fun i => (m i).1)).seq (u.paid fun i => (m i).2)

theorem by_flag {U V : Row X Y} (test : X → Bool) (p : Fixed F test)
    (h : Bill F U) (k : Bill F V)
    (w : ∀ {x y t}, P x y t → 1 ≤ t ∧
      (test x = true → U x y t) ∧ (test x ≠ true → V x y t)) :
    Bill F P := by
  apply uniform
  intro I a b T r
  have bud : Budget T := fun i => (w (r i)).1
  exact Paid.split bud (p.paid a bud) (h.paid fun j => (w (r _)).2.1 j.property)
    (k.paid fun j => (w (r _)).2.2 j.property)

theorem deterministic (h : Bill F P) {y' : Y} (v : P x y t) (w : P x y' b) : y = y' := by
  obtain ⟨_,_,l⟩ := h
  exact (l v).1.symm.trans (l w).1

end Bill

/-- Real weights are for analysis only. The loop depth is an index. -/
inductive Walk (p : Row X X) : X → X → ℝ → ℕ → Prop
  | nil (x : X) : Walk p x x 0 0
  | cons {x y z : X} {t v : ℝ} {k : ℕ} (first : p x y t) (rest : Walk p y z v k) :
      Walk p x z (t+v) (k+1)

namespace Walk
variable {p : Row X X} {y z : X} {m : ℕ}

theorem one (h : p x y t) : Walk p x y t 1 := by simpa using cons h (.nil y)

theorem trans (h : Walk p x y t k) (l : Walk p y z b n) : Walk p x z (t+b) (k+n) := by
  induction h with
  | nil => simpa using l
  | cons v _ ih => simpa only [add_assoc,add_comm,add_left_comm] using cons v (ih l)

theorem charge (h : Walk p x y t k) {u : X → ℝ} {w : ℝ} (g : ∀ {x y t}, p x y t →
    u y + t ≤ u x + w) : u y + t ≤ u x + k*w := by
  induction h with
  | nil => simp
  | cons v _ ih => push_cast; linarith [g v]

theorem sum (h : Walk p x y t k) (g : ∀ {x y t}, p x y t → 1 ≤ t) : (k:ℝ) ≤ t := by
  induction h with
  | nil => simp
  | cons v _ ih => push_cast; linarith [g v]

end Walk


end NR15.Run
