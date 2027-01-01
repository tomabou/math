import FastLDMI.Blocking.Access

/-!
Closed scalar instructions for sparse sweeps. The only equality tests
are on indices, bits, field elements relative to zero, and individual
integer labels. The table operations are the verified path-copy subroutines
from Access. The root lookup is the weighted disjoint-set search there.
-/

namespace FastLDMI.Blocking.Sparse
open MM

inductive Leaf (K : Type) [Field K] [DecidableEq K] (n : ℕ) :
    {A B : Type} → (A → B) → Type 1 where
  | arg {A} : Leaf K n (@id A)
  | first {A B} : Leaf K n (@Prod.fst A B)
  | second {A B} : Leaf K n (@Prod.snd A B)
  | zero {A} : Leaf K n (fun _ : A => (0 : K))
  | one {A} : Leaf K n (fun _ : A => (1 : K))
  | plus : Leaf K n (fun x : K × K => x.1 + x.2)
  | minus : Leaf K n (fun x : K × K => x.1 - x.2)
  | times : Leaf K n (fun x : K × K => x.1 * x.2)
  | divide : Leaf K n (fun x : K × K => x.1 / x.2)
  | zeroTest : Leaf K n (fun x : K => decide (x = 0))
  | start {A} : Leaf K n (fun _ : A => (0 : ℕ))
  | extent {A} : Leaf K n (fun _ : A => n)
  | inc : Leaf K n (fun x : ℕ => x + 1)
  | add : Leaf K n (fun x : ℕ × ℕ => x.1 + x.2)
  | sub : Leaf K n (fun x : ℕ × ℕ => x.1 - x.2)
  | le : Leaf K n (fun x : ℕ × ℕ => decide (x.1 ≤ x.2))
  | same : Leaf K n (fun x : Fin n × Fin n => decide (x.1 = x.2))
  | rank : Leaf K n (fun x : Fin n => x.val)
  | make : Leaf K n (fun x : ℕ => if h : x < n then some (⟨x,h⟩ : Fin n) else none)
  | index : Leaf K n (fun x : ℕ => (x : ℤ))
  | scalar : Leaf K n Int.toNat
  | increase : Leaf K n (fun x : ℤ × ℤ => x.1 + x.2)
  | decrease : Leaf K n (fun x : ℤ × ℤ => x.1 - x.2)
  | before : Leaf K n (fun x : ℤ × ℤ => decide (x.1 ≤ x.2))
  | bit {A} (b : Bool) : Leaf K n (fun _ : A => b)
  | both : Leaf K n (fun x : Bool × Bool => x.1 && x.2)
  | either : Leaf K n (fun x : Bool × Bool => x.1 || x.2)
  | neg : Leaf K n Bool.not
  | nil {A B} : Leaf K n (fun _ : A => ([] : List B))
  | cons {A} : Leaf K n (fun x : A × List A => x.1 :: x.2)
  | empty {A B} : Leaf K n (fun _ : A => (none : Option B))
  | some {A} : Leaf K n (@Option.some A)
  | fill {B} : Leaf K n (fun x : B => fun _ : Fin n => x)
  | read {B} : Leaf K n (fun z : (Fin n → B) × Fin n => z.1 z.2)
  | write {B} : Leaf K n
      (fun z : (Fin n → B) × Fin n × B => Function.update z.1 z.2.1 z.2.2)
  | locate : Leaf K n
      (fun z : Store (Fin n) K × Fin n => representative n z.1 z.2)

namespace Leaf
variable {n : ℕ} {K A B : Type} [Field K] [DecidableEq K] {f : A → B}

/-- Scalar operands that are displayed as pairs are fetched by their
two individual slots, even when the pair was just constructed. -/
def run {A B : Type} {f : A → B} (p : Leaf K n f) (x : A) : Result B :=
  match p with
  | .arg => ⟨x,1⟩
  | .first => ⟨x.1,1⟩
  | .second => ⟨x.2,1⟩
  | .zero => ⟨0,1⟩
  | .one => ⟨1,1⟩
  | .zeroTest => ⟨decide (x = 0),1⟩
  | .start => ⟨0,1⟩
  | .extent => ⟨n,1⟩
  | .inc => ⟨x+1,1⟩
  | .rank => ⟨x.val,1⟩
  | .index => ⟨(x:ℤ),1⟩
  | .bit b => ⟨b,1⟩
  | .neg => ⟨!x,1⟩
  | .nil => ⟨[],1⟩
  | .empty => ⟨none,1⟩
  | .plus => ⟨x.1+x.2,1+1+1⟩
  | .minus => ⟨x.1-x.2,1+1+1⟩
  | .times => ⟨x.1*x.2,1+1+1⟩
  | .add => ⟨x.1+x.2,1+1+1⟩
  | .sub => ⟨x.1-x.2,1+1+1⟩
  | .le => ⟨decide (x.1 ≤ x.2),1+1+1⟩
  | .same => ⟨decide (x.1 = x.2),1+1+1⟩
  | .increase => ⟨x.1+x.2,1+1+1⟩
  | .decrease => ⟨x.1-x.2,1+1+1⟩
  | .before => ⟨decide (x.1 ≤ x.2),1+1+1⟩
  | .both => ⟨x.1 && x.2,1+1+1⟩
  | .either => ⟨x.1 || x.2,1+1+1⟩
  | .scalar => ⟨x.toNat,1+1+1+1⟩
  | .make => ⟨if h : x < n then Option.some ⟨x,h⟩ else none,1+1+1+1⟩
  | .cons => ⟨x.1 :: x.2,1+1+3⟩
  | .some => ⟨Option.some x,2⟩
  | .divide => ⟨if x.2 = 0 then 0 else x.1 / x.2,1+1+1+1+1⟩
  | .fill => ⟨fun _ => x,2⟩
  | .read =>
    let r := lookup x.1 x.2
    ⟨r.value,2+r.cost⟩
  | .write =>
    let r := edit x.1 x.2.1 x.2.2
    ⟨r.value,4+r.cost⟩
  | .locate =>
    let r := resolve x.1 x.2
    ⟨r.value,2+r.cost⟩

theorem spec (p : Leaf K n f) (x : A) :
    (p.run x).value = f x ∧ (p.run x).cost ≤ price n + 4 := by
  have pos := price_pos n
  cases p with
  | divide =>
    simp only [run]
    split
    · rename_i h; simp [h]; omega
    exact ⟨rfl,by omega⟩
  | read =>
    have le := lookup_le x.1 x.2
    have p := price_le n
    exact ⟨rfl,by simp only [run]; omega⟩
  | write =>
    have le := edit_le x.1 x.2.1 x.2.2
    exact ⟨rfl,by simp only [run]; omega⟩
  | locate =>
    obtain ⟨a,b⟩ := resolve_spec x.1 x.2
    exact ⟨a,by simp only [run]; omega⟩
  | _ => exact ⟨rfl,by simp only [run]; omega⟩

end Leaf
end FastLDMI.Blocking.Sparse
