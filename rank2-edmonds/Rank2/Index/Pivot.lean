import Rank2.Index.Join
import Rank2.Fast.Contract

/-! Pivot values and normalized scalar keys in one node. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K}

abbrev Node (n : ℕ) := Both (Point n) (Ids n)
abbrev Gate (d n : ℕ) := Both (Both (Point d) (Dict n)) (Both (Node n) (Node n))

def left (d : ℕ) (i : Fin n) : Code (Gate d n) Scalar :=
  atIdx (.seq (.seq .snd .fst) .fst) i
def right (d : ℕ) (i : Fin n) : Code (Gate d n) Scalar :=
  atIdx (.seq (.seq .snd .snd) .fst) i
def pivot (d : ℕ) (i : Fin n) : Code (Gate d n) Scalar :=
  .cond (.isZero (left d i)) (right d i) (left d i)

def name (d : ℕ) (e : Bool) (i : Fin n) : Code (Gate d n) Scalar :=
  .divide (if e then left d i else right d i) (pivot d i)

def key (e : Bool) (x y : K) := if e then top x y else bot x y

variable {p q : Fin n → K} {f t : Fin n → Fin n} {L : Fin n → Fin n → Fin n}

theorem both_ok (z : Fin d → K) (L : Fin n → Fin n → Fin n) (f t : Fin n → Fin n)
    (hp : Stage.Bounded g h p) (hq : Stage.Bounded g h q) :
    Cost g (.snd : Code (Gate d n) _) ((z,L),(p,f),(q,t)) ((p,f),(q,t)) 0 h :=
  ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,⟨hp,fun _ => trivial⟩,hq,fun _ => trivial⟩

theorem pivot_ok (hp : Stage.Bounded g h p) (hq : Stage.Bounded g h q) (i : Fin n) :
    Cost g (pivot d i) ((z,L),(p,f),(q,t)) (pick (p i) (q i)) 6 h := by
  have he := both_ok z L f t hp hq
  have ha := he.left.left.get i
  have hb := he.right.left.get i
  have ht : Cost g (if decide (p i = 0) then right d i else left d i) ((z,L),(p,f),(q,t))
      (pick (p i) (q i)) 2 h := by
    by_cases h₀ : p i = 0
    · simp only [pick,h₀,decide_true,ite_true]; exact hb
    · simp only [pick,h₀,decide_false,ite_false]; exact ha
  exact (Cost.cond (p:=right d i) (q:=left d i) ha.test ht).weaken le_rfl (max_le le_rfl le_rfl)

theorem key_ok (hp : Stage.Bounded g h p) (hq : Stage.Bounded g h q) (e : Bool) (i : Fin n) :
    Cost g (name d e i) ((z,L),(p,f),(q,t)) (key e (p i) (q i)) 10 (h+h+3) := by
  have he := both_ok z L f t hp hq
  cases e
  · exact (he.right.left.get i).divide (pivot_ok hp hq i)
  · exact (he.left.left.get i).divide (pivot_ok hp hq i)

def tag (l : Fast.Labels d n) (e : Bool) : Code (Gate d n) (Ids n) :=
  .seq (.pair (.seq .fst .fst) (.tab (name d e))) l

def bump (P : ℕ[X]) (n h : ℕ) := h+h+3 + P.eval (h+n+(h+h+3))

theorem tag_ok {a : Fast.Labels d n} (ha : Fast.LabelsOK a w P) (hz : Stage.Alphabet g h z)
    (hp : Stage.Bounded g h p) (hq : Stage.Bounded g h q) (e : Bool) :
    ∃ k, Cost g (tag a e) ((z,L),(p,f),(q,t)) k (n*12+w) (bump P n h) ∧
      ∀ i j, k i = k j ↔ key e (p i) (q i) = key e (p j) (q j) := by
  let X : Gate d n K := ((z,L),(p,f),(q,t))
  have hz' : Cost g (.seq .fst .fst : Code (Gate d n) _) X z 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hz.2⟩
  have hk := Cost.table (fun i => key_ok (z:=z) (L:=L) (f:=f) (t:=t) hp hq e i)
  rw [Fintype.card_fin] at hk
  obtain ⟨k,hm,_,he⟩ := ha K g h (h+h+3) z _ hz hk.low
  exact ⟨k,⟨(seq_meets (hz'.pair hk).run hm).weaken (by omega) (by unfold bump; omega),
    fun _ => trivial⟩,he⟩

end Rank2.Keys
