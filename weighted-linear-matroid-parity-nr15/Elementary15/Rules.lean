import Scope15

/-!
# Elementary cost rules for a typed code tree

`Exec p q x y t` is a derivation of output `y` in `t` charged units from
`x` with one slot of size `q` per read. The normal root slot is 1.
No rule quotes the evaluator. The premise for a suspended entry must
hold at every index, and even its nested evaluation is a derivation.

The sequences in the recursive rule are proof witnesses for consecutive
states, not data supplied to the program. Each state is obtained by the
preceding child, recursive call and join, starting at the computed initial
state. Only the selected branch of a conditional needs a derivation.
-/
set_option autoImplicit false
namespace NR15.Elementary
open NR53

inductive Exec {F : Type} [Field F] [DecidableEq F] :
    {A B : Type} → Code F A B → ℕ → A → B → ℕ → Prop where
  | id {X : Type} (q : ℕ) (x : X) : Exec .id q x x 0
  | fst {X Y : Type} (q : ℕ) (x : X × Y) : Exec .fst q x x.1 0
  | snd {X Y : Type} (q : ℕ) (x : X × Y) : Exec .snd q x x.2 0
  | seq {X Y Z : Type} {p : Code F X Y} {u : Code F Y Z} {q t s : ℕ} {x : X} {y : Y} {z : Z} :
      Exec p q x y t → Exec u q y z s → Exec (.seq p u) q x z (t+s)
  | pair {X Y Z : Type} {p : Code F X Y} {u : Code F X Z} {q t s : ℕ} {x : X} {y : Y} {z : Z} :
      Exec p q x y t → Exec u q x z s → Exec (.pair p u) q x (y,z) (t+s)
  | yes {X Y : Type} {test : Code F X Bool} {p u : Code F X Y} {q t s : ℕ} {x : X} {y : Y} :
      Exec test q x true t → Exec p q x y s → Exec (.branch test p u) q x y (t+1+s)
  | no {X Y : Type} {test : Code F X Bool} {p u : Code F X Y} {q t s : ℕ} {x : X} {y : Y} :
      Exec test q x false t → Exec u q x y s → Exec (.branch test p u) q x y (t+1+s)
  | bit {X : Type} (q : ℕ) (x : X) (c : Bool) : Exec (.bit c) q x c 1
  | num {X : Type} (q : ℕ) (x : X) (c : ℕ) : Exec (.num c) q x c 1
  | int {X : Type} (q : ℕ) (x : X) (c : ℤ) : Exec (.int c) q x c 1
  | lit {X : Type} (q : ℕ) (x : X) (c : F) : Exec (.lit c) q x c 1
  | add (q : ℕ) (x : F × F) : Exec .add q x (x.1 + x.2) 1
  | sub (q : ℕ) (x : F × F) : Exec .sub q x (x.1 - x.2) 1
  | mul (q : ℕ) (x : F × F) : Exec .mul q x (x.1 * x.2) 1
  | divZero (q : ℕ) (x : F × F) : x.2 = 0 → Exec .divSafe q x 0 1
  | divideField (q : ℕ) (x : F × F) : x.2 ≠ 0 → Exec .divSafe q x (x.1/x.2) 2
  | isZero (q : ℕ) (x : F) : Exec .isZero q x (decide (x = 0)) 1
  | plus (q : ℕ) (x : ℤ × ℤ) : Exec .plus q x (x.1 + x.2) 1
  | minus (q : ℕ) (x : ℤ × ℤ) : Exec .minus q x (x.1 - x.2) 1
  | scale (q : ℕ) (x : ℕ × ℤ) : Exec .scale q x ((x.1:ℤ) * x.2) 1
  | half (q : ℕ) (x : ℤ) : Exec .half q x (x / 2) 1
  | clip (q : ℕ) (x : ℤ) : Exec .clip q x (if x < 0 then 0 else x.toNat) 3
  | le (q : ℕ) (x : ℤ × ℤ) : Exec .le q x (decide (x.1 ≤ x.2)) 1
  | inc (q : ℕ) (x : ℕ × ℕ) : Exec .inc q x (x.1 + x.2) 1
  | dec (q : ℕ) (x : ℕ × ℕ) : Exec .dec q x (x.1 - x.2) 1
  | times (q : ℕ) (x : ℕ × ℕ) : Exec .times q x (x.1 * x.2) 1
  | quotZero (q : ℕ) (x : ℕ × ℕ) : x.2 = 0 → Exec .quot q x 0 1
  | quotient (q : ℕ) (x : ℕ × ℕ) : x.2 ≠ 0 → Exec .quot q x (x.1 / x.2) 2
  | remZero (q : ℕ) (x : ℕ × ℕ) : x.2 = 0 → Exec .rem q x x.1 1
  | remainder (q : ℕ) (x : ℕ × ℕ) : x.2 ≠ 0 → Exec .rem q x (x.1 % x.2) 2
  | lt (q : ℕ) (x : ℕ × ℕ) : Exec .lt q x (decide (x.1 < x.2)) 1
  | eq (q : ℕ) (x : ℕ × ℕ) : Exec .eq q x (decide (x.1 = x.2)) 1
  | empty {Y : Type} (q : ℕ) (x : Y) : Exec .empty q x (fun _ => x) 1
  | get {Y : Type} (q : ℕ) (x : Mem Y × ℕ) : 1 ≤ q → Exec .get q x (x.1 x.2) q
  | put {Y : Type} (q : ℕ) (x : (Mem Y × ℕ) × Y) :
      Exec .put q x (store x.1.1 x.1.2 x.2) 1
  | loopZero {X S : Type} {p : Code F ((X × ℕ) × S) S} (q : ℕ) (x : X) (s : S) :
      Exec (.loop p) q ((x,0),s) s 1
  | loopStep {X S : Type} {p : Code F ((X × ℕ) × S) S}
      {q i t u : ℕ} {x : X} {s a b : S} :
      Exec (.loop p) q ((x,i),s) a t → Exec p q ((x,i),a) b u →
      Exec (.loop p) q ((x,i+1),s) b (t+u+2)
  | halveStop {S : Type} {p : Code F (ℤ × S) S} {z : ℤ} (q : ℕ) (s : S) :
      ¬ 2 ≤ z → Exec (.halveLoop p) q (z,s) s 3
  | halveNext {S : Type} {p : Code F (ℤ × S) S}
      {z : ℤ} {q t u : ℕ} {s a b : S} :
      2 ≤ z → Exec p q (z,s) a t → Exec (.halveLoop p) q (z/2,a) b u →
      Exec (.halveLoop p) q (z,s) b (4+t+u)
  | leaf {X Y S : Type} {p : Code F X Y} {start : Code F (X × ℕ) (ℕ × S)}
      {child : Code F (((X × ℕ) × ℕ) × S) X}
      {join : Code F ((((X × ℕ) × ℕ) × S) × Y) S} {finish : Code F ((X × ℕ) × S) Y}
      {q t : ℕ} {x : X} {y : Y} :
      Exec p q x y t → Exec (.divide p start child join finish) q (x,0) y (t+1)
  | node {X Y S : Type} {p : Code F X Y} {start : Code F (X × ℕ) (ℕ × S)}
      {child : Code F (((X × ℕ) × ℕ) × S) X}
      {join : Code F ((((X × ℕ) × ℕ) × S) × Y) S} {finish : Code F ((X × ℕ) × S) Y}
      {q d n t u : ℕ} {x : X} {y : Y}
      (s : ℕ → S) (total : ℕ → ℕ) (arg : ℕ → X) (res : ℕ → Y)
      (a b c : ℕ → ℕ) :
      Exec start q (x,d) (n,s 0) t → total 0 = 1 →
      (∀ i, i < n → Exec child q (((x,d),i),s i) (arg i) (a i)) →
      (∀ i, i < n → Exec (.divide p start child join finish) q (arg i,d) (res i) (b i)) →
      (∀ i, i < n → Exec join q ((((x,d),i),s i),res i) (s (i+1)) (c i)) →
      (∀ i, i < n → total (i+1) = total i + (a i + b i + c i) + 2) →
      Exec finish q ((x,d),s n) y u →
      Exec (.divide p start child join finish) q (x,d+1) y (2+t+total n+u)
  | scope {X Y : Type} {reader : Scope.ReaderChip F X} {boundary : Scope.Seal F Y}
      {body : Code F (X × Scope.Sheets F) Y} {q w n k t u : ℕ}
      {x : X} {y z : Y} (cells : Scope.Sheets F) (cost : ℕ → ℕ → ℕ → ℕ) :
      k = (1+q) * (1+reader.charge w) →
      (∀ i j l, Exec reader.code (1+q) ((x,i,j,l),w) (cells i j l) (cost i j l)) →
      (∀ i j l, (1+q) + cost i j l ≤ k) →
      Exec body k (x,cells) y t →
      Exec (ReadAudit.project boundary) k (y,n) z u →
      Exec (.scope reader boundary body) (1+q) ((x,w),n) z (t+u)

end NR15.Elementary
