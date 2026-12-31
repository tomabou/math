import Rank2.Internal.AuditInput
import Rank2.Rules

/-! A restricted sublanguage of the original costed pseudocode. It has
no auxiliary index arithmetic, computed addresses or table updates. The
only integer literal is bounded. The two allocated table types are an
output of bits and one-cell scalar temporaries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Normal
open Run Audit

variable {A B C : Wire} {n p m l d b w : ℕ} {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}


inductive Simple (N : ℕ) : {A B : Wire} → Code A B → Prop where
  | arg {A : Wire} : Simple N (Code.arg (A := A))
  | fst {A B : Wire} : Simple N (Code.fst (A := A) (B := B))
  | snd {A B : Wire} : Simple N (Code.snd (A := A) (B := B))
  | seq {A B C : Wire} {p : Code A B} {q : Code B C} :
      Simple N p → Simple N q → Simple N (p.seq q)
  | keep {A B C : Wire} {p : Code A B} {q : Code (Both A B) C} :
      Simple N p → Simple N q → Simple N (p.keep q)
  | pair {A B C : Wire} {p : Code A B} {q : Code A C} :
      Simple N p → Simple N q → Simple N (p.pair q)
  | lit {A : Wire} (c : Bool) : Simple N (Code.lit (A := A) c)
  | op {A : Wire} {p q : Code A Scalar} (o : Arith) :
      Simple N p → Simple N q → Simple N (Code.op o p q)
  | test {A B : Wire} {t : Code A Scalar} {p q : Code A B} :
      Simple N t → Simple N p → Simple N q →
      Simple N (Code.cond t.isZero p q)
  | flag {A : Wire} (c : Bool) : Simple N (Code.flag (A := A) c)
  | number {A : Wire} {i : ℕ} : i ≤ N → Simple N (Code.number (A := A) i)
  | get {A B : Wire} {r : ℕ} {p : Code A (Table (Fin r) B)} (i : Fin r) :
      r ≤ N → Simple N p → Simple N (p.atIdx i)
  | cell {A : Wire} {p : Code A Scalar} :
      Simple N p → Simple N (Code.tab (fun _ : Fin 1 => p))
  | mask {A : Wire} {r : ℕ} {p : Fin r → Code A Flag} :
      r ≤ N → (∀ i, Simple N (p i)) → Simple N (.tab p)

abbrev Sources (A : Wire) (d : ℕ) := Fin d → Code A Scalar

def extend (v : Sources A d) : Sources (Both A (Point 1)) (d+1) :=
  Fin.cons ((Code.snd : Code (Both A (Point 1)) _).atIdx 0)
    (fun i => Code.seq .fst (v i))

def fetch : Address n p m → Code (Data n p m) Scalar
  | .inl (i,j) => ((Code.fst.atIdx i).atIdx j)
  | .inr (.inl (k,i,j)) => (((Code.seq .snd .fst).atIdx k).atIdx i).atIdx j
  | .inr (.inr (k,i,j)) => (((Code.seq .snd .snd).atIdx k).atIdx i).atIdx j

def sources (n p m : ℕ) : Sources (Data n p m) (registers n p m) :=
  fun i => fetch ((indices n p m).symm i)

def cap (n p m : ℕ) := 2 + n + p + m

theorem extend_simple (hd : 1 ≤ b) {v : Sources A d}
    (hv : ∀ i, Simple b (v i)) : ∀ i, Simple b (extend v i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact Simple.get 0 hd Simple.snd
  | succ i =>
    rw [extend,Fin.cons_succ]
    exact Simple.seq Simple.fst (hv i)

theorem fetch_simple (u : Address n p m) : Simple (cap n p m) (fetch u) := by
  unfold cap
  rcases u with ⟨i,j⟩|⟨k,i,j⟩|⟨k,i,j⟩
  · exact .get j (by omega) (.get i (by omega) .fst)
  · exact .get j (by omega) (.get i (by omega) (.get k (by omega) (.seq .snd .fst)))
  · exact .get j (by omega) (.get i (by omega) (.get k (by omega) (.seq .snd .snd)))

end Rank2.Normal
