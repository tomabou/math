import FastLDMI.Tier.Stream.Tick

/-!
# Chronological stream compiler

Two reserved auxiliary slots per instruction suffice. The compiler visits
the bottom-first tape once and prepends each resulting block. No concatenation
of two materialized lists is used.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Stream
open Polar Arbor Traverse Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ} {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}
  {es : List (Entry V K)}

open MM MM.Schur Polar.Frontier
variable {m n k H : ℕ} {e : V ≃ Fin m} {u w : Fin n}
  {G : Sq K (m+n)} {xs ys : Material.Program K (m+n)}

open Material


abbrev GridSize (m k : ℕ) := m+(k+k)
abbrev Jobs (V K : Type) (k : ℕ) := Fin k → Entry V K
abbrev Queue (K : Type) (m k : ℕ) := Program K (GridSize m k)

def left (i : Fin k) := Fin.castAdd k i
def right (i : Fin k) := Fin.natAdd k i

def slice (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) (i : Fin k) :=
  tick r e (F i) (left i) (right i)

def body (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) :
    (j : ℕ) → j ≤ k → Queue K m k
  | 0,_ => []
  | j+1,h => slice r e F ⟨j,h⟩ ++ body r e F j (Nat.le_of_succ_le h)

def setOf (k j : ℕ) := univ.filter (fun i : Fin k => i.val < j)

theorem set_zero (k : ℕ) : Stream.setOf k 0 = ∅ := by simp [Stream.setOf]

theorem set_step (i : Fin k) :
    Stream.setOf k (i.val+1) = insert i (Stream.setOf k i.val) := by
  ext j
  simp only [Stream.setOf,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
  omega

theorem sum_step {R : Type} [AddCommMonoid R] (f : Fin k → R) (i : Fin k) :
    (∑ h ∈ Stream.setOf k (i.val+1), f h) = f i + ∑ h ∈ Stream.setOf k i.val, f h := by
  rw [set_step,sum_insert (by simp [Stream.setOf])]

theorem set_all (k : ℕ) : Stream.setOf k k = univ := by
  ext i
  simp [Stream.setOf]

def produce (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) (i : Fin k)
    (tail : Queue K m k) := do
  let s ← read F i
  let w ← ref (left i)
  let u ← other k i
  enqueue r e s w u tail

def stream (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) :=
  steps [] (produce r e F) k le_rfl

omit [Fintype V] in
theorem produce_val (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) (i : Fin k)
    (tail : Queue K m k) :
    (produce r e F i tail).val = slice r e F i ++ tail := by
  simp only [produce,bind_val,Pulse.read,ref_val,enqueue_val]
  rfl

omit [Fintype V] in
theorem stream_val (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) :
    (stream r e F).val = body r e F k le_rfl := by
  have z (j : ℕ) (h : j ≤ k) :
      (steps [] (produce r e F) j h).val = body r e F j h := by
    induction j with
    | zero => rfl
    | succ j ih => rw [steps_succ _ _ (⟨j,h⟩ : Fin k),produce_val,ih,body]
  exact z k le_rfl

def fee (r : Axis V) (m k : ℕ) (s : Entry V K) :=
  32+2304*((m+(k+k)+1)*(1+s.charge.1)+s.charge.2+pairs r s)

theorem produce_time (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) (i : Fin k)
    (tail : Queue K m k) :
    (produce r e F i tail).time+9 ≤ fee r m k (F i) := by
  have u : (other k i).val = right i := rfl
  have p := enqueue_time r e (F i) (left i) (right i) tail
  simp only [produce,bind_time,Pulse.read,ref_time,ref_val,u,fee]
  rw [show (other k i).time = 5 from rfl]
  omega

theorem stream_time (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) :
    (stream r e F).time ≤ 3 + ∑ i, fee r m k (F i) := by
  have z (j : ℕ) (h : j ≤ k) :
      (steps [] (produce r e F) j h).time ≤
        3 + ∑ i ∈ Stream.setOf k j, fee r m k (F i) := by
    induction j with
    | zero => rw [set_zero,sum_empty]; exact le_rfl
    | succ j ih =>
      let i : Fin k := ⟨j,h⟩
      have a := ih (Nat.le_of_succ_le h)
      have b := produce_time r e F i (steps [] (produce r e F) j (Nat.le_of_succ_le h)).val
      rw [steps,sum_step _ i]
      simp only [bind_time,ref_val,ref_time,plus,i] at *
      omega
  simpa only [stream,set_all] using z k le_rfl

end
end FastLDMI.Tier.Stream
