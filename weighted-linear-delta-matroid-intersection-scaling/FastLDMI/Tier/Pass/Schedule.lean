import FastLDMI.Tier.Pass.Wall

/-! # Schedule a marked or unmarked pass by a pair of scalar tests -/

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


variable {X : Type}

def serves (x : Bool) (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (i : Fin k) :=
  if x then idle t e D F i else live t e D F i

instance (x : Bool) (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k) :
    DecidablePred (serves x t e D F) :=
  fun i => by unfold serves; split <;> infer_instance

def visit (x : Bool) (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (p : Fin k → Traverse.Entry V K → X → Pulse X)
    (i : Fin k) (w : X) := do
  let s ← read F i
  let b ← testBig r t s
  test b (fun _ => ref w) fun _ => do
    let d ← present r e D s
    let v ← Pulse.xor x d
    test v (fun _ => p i s w) (fun _ => ref w)

def visitFee (n : ℕ) := 68+n*44

omit [Field K] [Fintype V]

theorem serves_iff (x : Bool) (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (i : Fin k) :
    serves x t e D F i ↔ ¬big t (F i) ∧ x ≠ (present r e D (F i)).val := by
  cases x <;> simp [serves,idle,live,tiny,high,present_val]

theorem visit_val (x : Bool) (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (p : Fin k → Traverse.Entry V K → X → Pulse X)
    (i : Fin k) (w : X) :
    (visit x t r e D F p i w).val =
      if serves x t e D F i then (p i (F i) w).val else w := by
  simp only [visit,bind_val,Pulse.read,test_val,ref_val,Pulse.xor,decide_eq_true_eq,testBig_val,
    serves_iff x t r]
  split_ifs <;> tauto

theorem visit_time (x : Bool) (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (p : Fin k → Traverse.Entry V K → X → Pulse X)
    (i : Fin k) (w : X) :
    (visit x t r e D F p i w).time + 11 ≤
      visitFee r.len + if serves x t e D F i then (p i (F i) w).time else 0 := by
  have a := testBig_time r t (F i)
  have b := present_time r e D (F i)
  simp only [visit,bind_time,Pulse.read,test_time,ref_time,Pulse.xor,decide_eq_true_eq,testBig_val,
    serves_iff x t r,visitFee]
  split_ifs <;> first | omega | tauto

end
end FastLDMI.Tier.Pass
