import GMP.Time.Search.HI
import GMP.Tree.Chart

/-!
# Uniform integer names of the HI vertices

Index zero is unused. The original endpoint positions are followed by
the singleton rows and then by a reserved tail of pairs. A fixed
decoder is used only to interpret the output in the proof.
-/

namespace GMP.Search.Names

open UMP UMP.HI UMP.HI.Reverse GMP.Search.Ordered.Input

variable {m n : ℕ}

def aux (n m i : ℕ) (b : Bool) := 2*m+n+2*i+b.toNat+1

def num : Node n m → ℕ
  | .inl e => Tree.inputId e
  | .inr (.inl z) => Tree.rootId m z
  | .inr (.inr (i,b)) => aux n m i.val b

def decode (n m j : ℕ) : Node n m :=
  let u := j-1
  if hi : u < 2*m then .inl (⟨u/2,by omega⟩,u%2 == 1)
  else if hr : u < 2*m+n then .inr (.inl ⟨u-2*m,by omega⟩)
  else
    let v := u-(2*m+n)
    .inr (.inr (Fin.ofNat (2*m+n+1) (v/2),v%2 == 1))

theorem positive (x : Node n m) : 0 < num x := by
  rcases x with e|z|⟨i,b⟩ <;> simp [num,Tree.inputId,Tree.rootId,aux]

theorem bound (x : Node n m) : num x < Tree.capacity n m := by
  rcases x with e|z|⟨i,b⟩
  · have := Tree.inputId_bounds e
    unfold Tree.capacity
    rw [num]
    omega
  · have := Tree.rootId_bounds m z
    unfold Tree.capacity
    rw [num]
    omega
  · cases b <;> simp [num,aux,Tree.capacity] <;> omega

@[simp] theorem decode_num (x : Node n m) : decode n m (num x) = x := by
  rcases x with ⟨i,b⟩|z|⟨i,b⟩
  · cases b <;> simp [num,Tree.inputId]
    all_goals
      unfold decode
      dsimp only
      split
      · simp [Fin.ext_iff] <;> omega
      · omega
  · rw [num,Tree.rootId]
    unfold decode
    dsimp only
    split
    · omega
    split
    · simp
    · omega
  · cases b <;> simp [num,aux]
    all_goals
      unfold decode
      dsimp only
      split
      · omega
      split
      · omega
      simp only [Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff,Fin.val_ofNat]
      constructor
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · simp <;> omega

theorem injective : Function.Injective (@num n m) :=
  Function.LeftInverse.injective decode_num

theorem width (n m : ℕ) : Fintype.card (Node n m) = 6*m+3*n+2 := by
  simp [Node,Dictionary.Vertex,Fintype.card_sum,Fintype.card_prod]
  omega

variable {F : Type} [Field F] [DecidableEq F] (A : PairMatrix F n m) (s : UMP.Selection m)

theorem dimensions_eq : dimensions A s = (6*m+3*n+2,2*m) :=
  Prod.ext (width n m) input_size

theorem reserve_num (i : ℕ) (b : Bool) (hi : i ≤ 2*m+n) :
    num ((config A s).reserve i b) = aux n m i b := by
  simp only [config,setup,num,Fin.val_ofNat,Nat.mod_eq_of_lt (show i < 2*m+n+1 by omega)]

theorem real_iff (x : Node n m) :
    (config A s).real x = true ↔ num x ≤ 2*m := by
  rcases x with e|z|⟨i,b⟩
  · exact iff_of_true rfl (Tree.inputId_bounds e).2
  · exact iff_of_false Bool.false_ne_true (Tree.rootId_bounds m z).1.not_ge
  · simp [config,setup,num,aux]
    omega

end GMP.Search.Names

