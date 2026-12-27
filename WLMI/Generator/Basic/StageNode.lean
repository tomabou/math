import WLMI.Language.SetupRun
import WLMI.Generator.Linear.StageHalves

/-! # A cost invariant for depth-first assembly with inherited data -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {m n a b k : ℕ}

def Below (n k i : ℕ) : Prop := i < 2^(n-k)

theorem Below.bits {i : ℕ} (hi : Below n k i) : i ≤ 2^n :=
  hi.le.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))

theorem Below.children {i : ℕ} (hi : Below n (k+1) i) (hk : k < n) :
    Below n k (2*i+1) ∧ Below n k (2*i) := by
  unfold Below at *
  rw [show n-k=n-(k+1)+1 by omega, pow_succ]
  omega

open WeightBits.SetupBits (Tick Allowed walkTrace)

theorem Gen.traverse_ok {α : Type} {leaf : ℕ → α → α × ℕ}
    {pivot : ℕ → ℕ → α → α × ℕ} {merge : ℕ → ℕ → α → α → α × ℕ}
    {u v : ∀ k, k ≤ n → ℕ → α} {l p r b : ℕ}
    {lg : ℕ → α → List Tick} {lp : ℕ → ℕ → α → List Tick}
    {lm : ℕ → ℕ → α → α → List Tick}
    (ha : ∀ i, Below n 0 i →
      let q := leaf i (u 0 (Nat.zero_le _) i)
      q.1 = v 0 (Nat.zero_le _) i ∧ q.2 ≤ l ∧ Allowed b (lg i (u 0 (Nat.zero_le _) i)))
    (hd : ∀ k (hk : k < n) i, Below n (k+1) i →
      u k hk.le (2*i+1) = u (k+1) hk i)
    (hb : ∀ k (hk : k < n) i, Below n (k+1) i →
      let q := pivot k i (v k hk.le (2*i+1))
      q.1 = u k hk.le (2*i) ∧ q.2 ≤ p ∧ Allowed b (lp k i (v k hk.le (2*i+1))))
    (hc : ∀ k (hk : k < n) i, Below n (k+1) i →
      let q := merge k i (v k hk.le (2*i+1)) (v k hk.le (2*i))
      q.1 = v (k+1) hk i ∧ q.2 ≤ r ∧
        Allowed b (lm k i (v k hk.le (2*i+1)) (v k hk.le (2*i))))
    (k : ℕ) (hk : k ≤ n) (i : ℕ) (hi : Below n k i) :
    let q := traverse leaf pivot merge k i (u k hk i)
    q.1 = v k hk i ∧ q.2 + (p+r+15) ≤ (l+2+(p+r+15))*2^k ∧
      Allowed b (walkTrace leaf pivot merge lg lp lm k i (u k hk i)) := by
  induction k generalizing i with
  | zero =>
    simp only [traverse,Model.addCost,pow_zero,mul_one]
    exact ⟨(ha i hi).1,by have := (ha i hi).2.1; omega,(ha i hi).2.2⟩
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := hi.children hk
    obtain ⟨x,y,sx⟩ := ih (Nat.le_of_lt hk) _ h₁
    obtain ⟨x',y',sx'⟩ := ih (Nat.le_of_lt hk) _ h₂
    obtain ⟨e,f,se⟩ := hb k hk i hi
    obtain ⟨g,h,sg⟩ := hc k hk i hi
    dsimp only at *
    rw [traverse,walkTrace,←hd k hk i hi]
    simp only [Model.addCost,x,e,x',pow_succ,←mul_assoc,Allowed.append]
    exact ⟨g,by omega,⟨⟨⟨by simp [Allowed],sx⟩,se⟩,sx'⟩,sg⟩

/-- The value at an address is specified top down. This specification may
use typed auxiliary data. Only its erased handle is ever given to the generator. -/
def descent {V : Type*} (n : ℕ) (z : V) (step : ∀ k, k < n → ℕ → V → V)
    (k t : ℕ) : V :=
  if h : k < n then
    let w := descent n z step (k+1) (t/2)
    if t%2 = 1 then w else step k h (t/2) w
  else z
termination_by n-k

section
variable {V : Type*} (z : V) (step : ∀ k, k < n → ℕ → V → V)
theorem descent_root : descent n z step n 0 = z := by
  rw [descent,dite_eq_right (by omega)]

theorem descent_first (hk : k < n) (t : ℕ) :
    descent n z step k (2*t+1) = descent n z step (k+1) t := by
  rw [descent,dite_eq_left hk]
  simp only [ite_eq_left (show (2*t+1)%2=1 by omega), show (2*t+1)/2=t by omega]

theorem descent_second (hk : k < n) (t : ℕ) :
    descent n z step k (2*t) = step k hk t (descent n z step (k+1) t) := by
  rw [descent,dite_eq_left hk]
  simp only [ite_eq_right (show ¬(2*t)%2=1 by omega), show (2*t)/2=t by omega]
end

end WLMI.Setup
end

/-! # Capturing invariant operands and charging the work at every tree node -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

/-- Keep the index space and scale. Supply a smaller tuple and a local
cost allowance to the code executed at each node. -/
def Zone.save (C : Zone) (X : SortTag) (u : C → X.El) (w : C → ℕ)
    (hw : ∀ i, 1 ≤ w i) : Zone :=
  ⟨C.ι,X,u,C.S,w,C.large,hw⟩

theorem Gen.localCode (C : Zone) {I : Type} (j : I → C) (t : I → X.El)
    {v : I → Y.El} (z : Makes (C.more X j t) Y v) (Z : SortTag) :
    ∃ (p : Gen ((C.input ⊠ₛ Z) ⊠ₛ X) Y) (e b : ℕ), ∀ i : I, ∀ a : Z.El,
      let r := p.run ((C.data (j i),a),t i)
      r.1 = v i ∧ r.2 ≤ 8+C.W (j i)*C.S (j i)^e ∧
        SafeGen (C.S (j i)^b) p ((C.data (j i),a),t i) := by
  obtain ⟨q,hq,h,safe⟩ := z
  obtain ⟨b,hb⟩ := safe.bound
  obtain ⟨e,he⟩ := h.bound
  let arg : Gen ((C.input ⊠ₛ Z) ⊠ₛ X) (C.input ⊠ₛ X) :=
    .pair (.seq (.atom .fst) (.atom .fst)) (.atom .snd)
  refine ⟨arg.seq ((Gen.frame C.dom X).seq q),e,b,?_⟩
  intro i a
  refine ⟨hq i,?_,SafeGen.seq.mpr ⟨by simp [arg,WeightBits.SetupBits.charge],
    SafeGen.seq.mpr ⟨Gen.frame_safe _ _ _,hb i⟩⟩⟩
  change 4+(4+(q.run ((C.more X j t).data i)).2) ≤ _
  rw [←add_assoc]
  exact Nat.add_le_add_left (he i) _

structure Walk (C : Zone) (Y : SortTag) (n : C → ℕ) where
  Token : C → Type 1
  initial : ∀ i, Token i
  step : ∀ i k, k < n i → ℕ → Token i → Token i
  seed : ∀ i, Token i → Y.El
  out : ∀ i k, k ≤ n i → ℕ → Token i → Y.El

namespace Walk
variable {n : C → ℕ} (s : Walk C Y n)

def point (i : C) (k t : ℕ) := descent (n i) (s.initial i) (s.step i) k t

def incoming (i : C) (k t : ℕ) := s.seed i (s.point i k t)

def value (i : C) (k : ℕ) (hk : k ≤ n i) (t : ℕ) :=
  s.out i k hk t (s.point i k t)

def result (i : C) := s.out i (n i) le_rfl 0 (s.initial i)

theorem root_in (i : C) : s.incoming i (n i) 0 = s.seed i (s.initial i) := by
  unfold incoming point; rw [descent_root]

theorem root_out (i : C) : s.value i (n i) le_rfl 0 = s.result i := by
  unfold value result point; rw [descent_root]

theorem left (i : C) (k : ℕ) (hk : k < n i) (t : ℕ) :
    s.point i k (2*t+1) = s.point i (k+1) t := descent_first _ _ hk _

theorem right (i : C) (k : ℕ) (hk : k < n i) (t : ℕ) :
    s.point i k (2*t) = s.step i k hk t (s.point i (k+1) t) := descent_second _ _ hk _

def leaf : Prop :=
  ∀ {D : Zone} {j : D → C}, Pull C D j → ∀ (t : D → ℕ), Ix D t →
    ∀ a : ∀ i, s.Token (j i), Makes D Y (fun i => s.seed (j i) (a i)) →
      Makes D Y (fun i => s.out (j i) 0 (Nat.zero_le _) (t i) (a i))

def pivot : Prop :=
  ∀ {D : Zone} {j : D → C}, Pull C D j → ∀ (k t : D → ℕ), Ix D k → Short D k → Ix D t →
    ∀ (hk : ∀ i, k i < n (j i)) (a : ∀ i, s.Token (j i)),
      Makes D Y (fun i => s.out (j i) (k i) (hk i).le (2*t i+1) (a i)) →
      Makes D Y (fun i => s.seed (j i) (s.step (j i) (k i) (hk i) (t i) (a i)))

def merge : Prop :=
  ∀ {D : Zone} {j : D → C}, Pull C D j → ∀ (k t : D → ℕ), Ix D k → Short D k → Ix D t →
    ∀ (hk : ∀ i, k i < n (j i)) (a : ∀ i, s.Token (j i)),
      Makes D Y (fun i => s.out (j i) (k i) (hk i).le (2*t i+1) (a i)) →
      Makes D Y (fun i => s.out (j i) (k i) (hk i).le (2*t i)
        (s.step (j i) (k i) (hk i) (t i) (a i))) →
      Makes D Y (fun i => s.out (j i) (k i+1) (hk i) (t i) (a i))

end Walk

end WLMI.Setup
end
