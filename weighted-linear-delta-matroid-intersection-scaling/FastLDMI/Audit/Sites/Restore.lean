import FastLDMI.Audit.Sites.Access
import FastLDMI.Audit.Sites.Coat

/-!
Masked calls edit a row in place. Save the original scalar at each
address before writing there. After the nested evaluation, pop the
saved cells in reverse order. The result also holds if an address was
visited more than once. The two passes use the full charge of `clear`.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
noncomputable section

def undo (r : V → K) : List (V × K) → Measured (V → K)
  | [] => ⟨r,steps [.jump]⟩
  | (i,x)::l =>
    let y := undo (Function.update r i x) l
    ⟨y.result,y.time+steps [.read,.jump,.read,.read,.write,.jump]⟩

def edit (M : Mask V) (bit : V → Bool) (u : V → V) (r : V → K) :
    List V → Measured ((V → K) × List (V × K))
  | [] => ⟨(r,[]),steps [.read,.jump]⟩
  | i::l =>
    let y := edit M bit u r l
    let t := M.ask (u i)
    let x := y.result.1 i
    let w := (i,x)::y.result.2
    let q := if bit i && t.result then Function.update y.result.1 i 0 else y.result.1
    ⟨(q,w),y.time+t.time+steps [
      .read,.jump,.read,.read,.read,.read,.write,.write,.jump,.write]⟩

theorem Mask.ask_time (M : Mask V) (i : V) : (M.ask i).time = 4 := by
  cases M with
  | dense => rfl
  | keyed e =>
    simp only [Mask.ask,quick]
    split <;> rfl

variable {M : Mask V} {bit : V → Bool} {u : V → V} {l : List V} {D : Finset V}

def Test (M : Mask V) (bit : V → Bool) (u : V → V) (l : List V) (D : Finset V) :=
  ∀ i ∈ l, (bit i && (M.ask (u i)).result) = true ↔ i ∈ D

theorem edit_exact (p : Test M bit u l D) (r : V → K) :
    let y := edit M bit u r l
    let a := undo y.result.1 y.result.2
    y.result.1 = (Coat.clear D r l).result ∧ a.result = r ∧
      y.time+a.time = (Coat.clear D r l).time := by
  induction l with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i l ih =>
    obtain ⟨q,e,t⟩ := ih (fun j x => p j (.tail _ x))
    simp only [edit,Coat.clear,p i (.head _),undo,M.ask_time]
    constructor
    · rw [q]
    by_cases b : i ∈ D
    · simp only [if_pos b,Function.update_idem,Function.update_eq_self,e,true_and]
      simp only [steps,List.length_cons,List.length_nil]
      omega
    simp only [if_neg b,Function.update_eq_self,e,true_and]
    simp only [steps,List.length_cons,List.length_nil]
    omega

theorem mask_test (a : M.Shows s) (b : ∀ i, bit i = true ↔ i ∈ D)
    (e : ∀ i ∈ l, i ∈ s) (u : V → V) : Test M bit u l (erased D u s) := by
  intro i w
  simp [a (u i),b,erased,e i w]

def maskCall (M : Mask V) (bit : V → Bool) (u : V → V) (xs : List V)
    (f : (V → K) → ℕ → K → Measured K)
    (eval : (V → K) → Measured (List K)) (r : V → K) : Measured (List K) :=
  let x := edit M bit u r xs
  let y := eval x.result.1
  let w := undo x.result.1 x.result.2
  let z := Coat.revise (f w.result) y.result 0
  ⟨z.result,x.time+w.time+y.time+z.time+steps [.read,.read,.jump,.read,.jump,.read,.read,.jump]⟩

theorem maskCall_exact (p : Test M bit u l D) (f : (V → K) → ℕ → K → Measured K)
    (eval : (V → K) → Measured (List K)) :
    maskCall M bit u l f eval = coverRows l D f eval := by
  funext r
  obtain ⟨a,b,c⟩ := edit_exact p r
  rw [a] at b c
  simp only [maskCall,coverRows,c,b,a]

end
end FastLDMI.Audit.Sites
