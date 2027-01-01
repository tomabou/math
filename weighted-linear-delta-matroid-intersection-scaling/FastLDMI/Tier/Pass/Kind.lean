import FastLDMI.Tier.Pass.Meter

/-! # Classifying jobs by size and actual selected coordinates -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Pass
open Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}


def marked (e : V ≃ Fin m) (D : Finset (Fin m)) (s : Traverse.Entry V K) :=
  ∃ i ∈ s.item.scope, e i ∈ D

instance (e : V ≃ Fin m) (D : Finset (Fin m)) (s : Traverse.Entry V K) :
    Decidable (marked e D s) := by unfold marked; infer_instance

def high (t : Policy) (F : Jobs V K k) (α : Fin k) := big t (F α)

def tiny (t : Policy) (F : Jobs V K k) (α : Fin k) := ¬high t F α

def live (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k) (α : Fin k) :=
  tiny t F α ∧ marked e D (F α)

def idle (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k) (α : Fin k) :=
  tiny t F α ∧ ¬marked e D (F α)

instance (t : Policy) (F : Jobs V K k) : DecidablePred (high t F) :=
  fun _ => inferInstanceAs (Decidable (big _ _))

instance (t : Policy) (F : Jobs V K k) : DecidablePred (tiny t F) :=
  fun i => inferInstanceAs (Decidable (¬high t F i))

instance (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k) :
    DecidablePred (live t e D F) :=
  fun i => inferInstanceAs (Decidable (tiny t F i ∧ marked e D (F i)))

instance (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k) :
    DecidablePred (idle t e D F) :=
  fun i => inferInstanceAs (Decidable (tiny t F i ∧ ¬marked e D (F i)))

def present (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m)) (s : Traverse.Entry V K) := do
  let a ← ref s.item
  let b ← ref a.scope
  let p ← ref e.toFun
  let q ← countOn r b fun i => do
    let j ← read p i
    bit D j
  Pulse.lt 0 q

omit [Field K] [Fintype V]

theorem present_val (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (s : Traverse.Entry V K) :
    (present r e D s).val ↔ marked e D s := by
  simp [present,bind_val,ref_val,countOn_val,Pulse.read,bit,Pulse.lt,card_pos,
    Finset.Nonempty,marked]

theorem present_time (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (s : Traverse.Entry V K) :
    (present r e D s).time ≤ 13+r.len*27 := by
  have t := countOn_le r s.item.scope (f:=fun i => do
    let j ← read e.toFun i
    bit D j) (n:=7) (fun _ => le_rfl)
  rw [present,bind_time,bind_time,bind_time,bind_time]
  simp only [ref_val,ref_time,Pulse.lt]
  omega

end
end FastLDMI.Tier.Pass
