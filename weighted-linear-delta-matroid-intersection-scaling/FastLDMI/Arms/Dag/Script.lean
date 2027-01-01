import FastLDMI.Arms.Dag.Term

/-! # A comparison script. Reports are scalar linear tests; reconstruction
marks are traversed only on the branch of a requested report. -/
open Finset
namespace FastLDMI.Arms.Dag

inductive Script (I K : Type)
  | empty
  | say (e : Term I K)
  | fork (left right : Script I K)
  | add (i : I) (body : Script I K)
  | lift (s : Finset I) (x : Symbol I K) (body : Script I K)

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {s t w r A L J : Finset I} {i j k a b : I} {φ : I → I}
    {M : I → Symbol I K} {x y : Symbol I K} {ρ : I → K}
    {P Q : Script I K} {d : Term I K} {u : ℕ}

namespace Script

def size : Script I K → ℕ
  | empty => 1
  | say e => e.size+1
  | fork p q => p.size+q.size+1
  | add _ p => p.size+1
  | lift _ _ p => p.size+1

def count : Script I K → ℕ
  | empty => 0
  | say _ => 1
  | fork p q => p.count+q.count
  | add _ p => p.count
  | lift _ _ p => p.count

def Silent (ρ : I → K) : Script I K → Prop
  | empty => True
  | say e => e.val ρ = 0
  | fork p q => p.Silent ρ ∧ q.Silent ρ
  | add _ p => p.Silent ρ
  | lift _ _ p => p.Silent ρ

omit [Fintype I] [LinearOrder I] in
@[simp] theorem silent_zero (p : Script I K) : p.Silent 0 := by
  induction p <;> simp_all [Silent]

inductive Win (M : I → Symbol I K) (ρ : I → K) : Script I K → Finset I → ℕ → Prop
  | say {d : Term I K} : d.val ρ ≠ 0 → Win M ρ (.say d) ∅ 0
  | left {p q t u} : Win M ρ p t u → Win M ρ (.fork p q) t u
  | right {p : Script I K} {q t u} : p.Silent ρ → Win M ρ q t u → Win M ρ (.fork p q) t u
  | add {i p t u} : Win M ρ p t u → Win M ρ (.add i p) (insert i t) (u+1)
  | lift {s} {x : Symbol I K} {p t w u} : Win M ρ p t u → Climb (view M 0) s (x.atRow 0) w →
      Win M ρ (.lift s x p) (t ∪ w) (u+w.card)

omit [Fintype I] in
theorem Win.spoken (m : Win M ρ P t u) : ¬P.Silent ρ := by
  induction m with
  | say n => exact n
  | left _ ih => exact fun m => ih m.1
  | right _ _ ih => exact fun m => ih m.2
  | add _ ih => exact ih
  | lift _ _ ih => exact ih

end Script

def Sharp (M : I → Symbol I K) (L : Finset I) (x y : Symbol I K)
    (ρ : I → K) (P : Script I K) :=
  ∀ t u, Script.Win M ρ P t u →
    Opt (view M ρ) L (x.atRow ρ) (y.atRow ρ) t ∧ u ≤ t.card

namespace Sharp
theorem rev (p : Sharp M L x y ρ P) : Sharp M L y x ρ P :=
  fun _ _ z => ⟨(p _ _ z).1.rev,(p _ _ z).2⟩

theorem restore (o : Ordered (view M ρ)) (d : Fade (view M ρ) L J)
    (p : Sharp M J x y ρ P) : Sharp M L x y ρ P :=
  fun _ _ z => ⟨(p _ _ z).1.restore o d,(p _ _ z).2⟩

theorem both (p : Sharp M L x y ρ P) (q : P.Silent ρ → Sharp M L x y ρ Q) :
    Sharp M L x y ρ (.fork P Q) := by
  intro t u v
  cases v with
  | left a => exact p _ _ a
  | right e a => exact q e _ _ a

theorem diff (k : I) (a : Sharp M L y (x.diff y k) ρ P) : Sharp M L x y ρ P :=
  fun _ _ z => ⟨(a _ _ z).1.diff k,(a _ _ z).2⟩

theorem unmask (o : Ordered (view M ρ)) (c : Clan (view M ρ) A L s (y.atRow ρ))
    (a : Sharp M L (x.mask s) y ρ P) : Sharp M L x y ρ P :=
  fun _ _ z => ⟨(a _ _ z).1.unmask o c,(a _ _ z).2⟩

end Sharp
end FastLDMI.Arms.Dag
