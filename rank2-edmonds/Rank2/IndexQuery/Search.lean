import Rank2.IndexQuery.Compare

/-! A left-first search can descend for two reasons, a final answer
or an excluded key. We charge all visited nodes to these paths. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local Finset
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K} [DecidableEq I]

namespace Tree
variable {t t' t₁ t₂ : Tree I} {S U : Finset I} {e : I} {x y : Fin n → K}
    {f : Fin n → Fin n} {X Y : Matrix (Fin n) I K}
open Large Large.Flow
variable [DecidableEq K] {u₀ : t.Bank n K} {u₁ : t₁.Bank n K} {u₂ : t₂.Bank n K}
  {i j : Fin n} {c : K} {a₀ : Node n K} {E : Finset I}

variable {A : Wire}
abbrev Input (n : ℕ) (t : Tree I) := Both Scalar (t.Bank n)

def check (t : Tree I) (i j : Fin n) (p : Code A (t.Input n)) :=
  Code.seq (.pair (.seq p .fst) (.seq (.seq p .snd) .fst)) (verify i j)

def subL (l r : Tree I) (p : Code A ((fork l r).Input n)) : Code A (l.Input n) :=
  .pair (.seq p .fst) (.seq (.seq (.seq p .snd) .snd) .fst)
def subR (l r : Tree I) (p : Code A ((fork l r).Input n)) : Code A (r.Input n) :=
  .pair (.seq p .fst) (.seq (.seq (.seq p .snd) .snd) .snd)

def search (i j : Fin n) (E : Finset I) :
    (t : Tree I) → Code A (t.Input n) → Flow A A (Option I)
  | .null,_ => ret none
  | .leaf e,p => if e ∈ E then ret none else
      test (check (.leaf e) i j p) (ret none) (ret (some e))
  | .fork l r,p =>
      test (check (.fork l r) i j p) (ret none) <|
        (search i j E l (subL l r p)).bind fun
          | some e => ret (some e)
          | none => search i j E r (subR l r p)

def Found (X : Matrix (Fin n) I K) (S E : Finset I) (i j : Fin n) (c : K) :
    Option I → Prop
  | none => Aligned X (S \ E) i j c
  | some e => e ∈ S ∧ e ∉ E ∧ X i e ≠ c * X j e

def found : Option I → ℕ
  | none => 0
  | some _ => 1

def toll (E : Finset I) (t : Tree I) (x : Option I) :=
  130+260*t.depth*((t.keys ∩ E).card+found x)

theorem toll_le (E : Finset I) (t : Tree I) (x : Option I) :
    toll E t x ≤ 260*(t.depth+1)*(E.card+1) := by
  have hc := card_le_card (inter_subset_right (s₁:=t.keys) (s₂:=E))
  have hf : found x ≤ 1 := by cases x <;> simp [found]
  have ht := Nat.mul_le_mul_left (260*t.depth) (Nat.add_le_add hc hf)
  unfold toll
  rw [Nat.mul_succ 260,Nat.add_mul,Nat.mul_succ 260]
  omega

end Tree
end Rank2.Keys

