import FastLDMI.Blocking.Term
import FastLDMI.Blocking.RankTwo
import FastLDMI.MM.Algebra
import Mathlib.Algebra.BigOperators.Fin

/-! The dynamic rectangle is a base and a list of pending outer products,
stored as two dense factors. A read evaluates just one dot product. -/

namespace FastLDMI.Blocking.Root
open MM

abbrev Buffer (K : Type) (m n k : ℕ) := Mat K m n × Mat K m k × Mat K k n

namespace Buffer
variable {K A : Type} [Field K] {m n k : ℕ}

def value (b : Buffer K m n k) (i : Fin m) (j : Fin n) :=
  b.1 i j - ∑ u, b.2.1 i u * b.2.2 u j

def nil (a : Mat K m n) : Buffer K m n 0 := (a,fun _ _ => 0,fun _ _ => 0)

@[simp] theorem nil_value (a : Mat K m n) : value (nil a) = a := by
  funext i j
  simp [value,nil]

abbrev Update (K : Type) (m n : ℕ) :=
  (Fin m → K) × (Fin m → K) × (Fin n → K) × (Fin n → K)

def attach (b : Buffer K m n k) (z : Update K m n) : Buffer K m n (k+2) :=
  (b.1,fun i j => frontTwo (z.1 i,z.2.1 i,b.2.1 i,j),
    fun j => frontTwo (z.2.2.1,z.2.2.2,b.2.2,j))

theorem value_attach (b : Buffer K m n k) (z : Update K m n) (i : Fin m) (j : Fin n) :
    value (attach b z) i j = value b i j - z.1 i * z.2.2.1 j - z.2.1 i * z.2.2.2 j := by
  unfold value
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [attach,frontTwo,Fin.cases_zero,Fin.cases_succ]
  ring

def patch (a : Mat K m n) (u v : Fin m) (p q : Fin n) : Update K m n :=
  (alpha a u v p q,beta a u v p q,a u,a v)

theorem attach_patch (b : Buffer K m n k) (u v : Fin m) (p q : Fin n) :
    value (attach b (patch (value b) u v p q)) = reduce (value b) u v p q := by
  funext i j
  exact value_attach b _ i j

open Term
variable [DecidableEq K]

def read (b : Term K A (Buffer K m n k)) (i : Term K A (Fin m)) (j : Term K A (Fin n)) :
    Term K A K :=
  (b.left.cell i j).sub (sum ((b.right.left.up.cell i.up snd).mul
    (b.right.right.up.cell snd j.up)))

theorem read_val (b : Term K A (Buffer K m n k)) (i : Term K A (Fin m)) (j : Term K A (Fin n))
    (x : A) : (read b i j).val x = value (b.val x) (i.val x) (j.val x) := by
  change (b.val x).1 (i.val x) (j.val x) - total (fun u => (b.val x).2.1 (i.val x) u * (b.val x).2.2 u (j.val x)) = _
  rw [total_eq]
  rfl

def attachCode : Term K (Buffer K m n k × Update K m n) (Buffer K m n (k+2)) :=
  let b : Term K (Buffer K m n k × Update K m n) (Buffer K m n k) := fst
  let z : Term K (Buffer K m n k × Update K m n) (Update K m n) := snd
  b.left.pair <| pair (tab (tab (front (z.left.up.up.get snd.up) (z.right.left.up.up.get snd.up)
    (b.right.left.up.up.get snd.up) snd)))
    (tab (front z.right.right.left.up z.right.right.right.up b.right.right.up snd))

theorem attachCode_val (b : Buffer K m n k) (z : Update K m n) :
    attachCode.val (b,z) = attach b z := rfl

end Buffer
end FastLDMI.Blocking.Root
