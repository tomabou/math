import FastLDMI.Audit.Sites.Dense

/-!
Two counted loops used for engine assembly. `array` stores the result of
each body at its own index. `tags` scans in increasing index order and
prepends successful pairs. Its result is already in descending order.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

variable {A : Type}

def array : (n : ℕ) → (Fin n → Measured A) → Measured (Fin n → A)
  | 0,_ => ⟨Fin.elim0,steps [.read,.jump]⟩
  | n+1,f =>
    let v := f 0
    let r := array n (fun i => f i.succ)
    ⟨Fin.cons (α:=fun _ => A) v.result r.result,
      r.time + (steps [.read,.jump,.add,.write] + v.time)⟩

theorem array_exact (f : Fin n → Measured A) :
    array n f = ⟨fun i => (f i).result,2 + ∑ i, (4 + (f i).time)⟩ := by
  induction n with
  | zero =>
    simp only [array]
    congr 1
    funext i; exact Fin.elim0 i
  | succ n ih =>
    rw [array,ih,Fin.sum_univ_succ]
    congr 1
    · funext i; cases i using Fin.cases <;> simp
    simp only [steps,List.length_cons,List.length_nil]
    omega

def tags : (n : ℕ) → (Fin n → Option A) → List A → Measured (List A)
  | 0,_,l => ⟨l,steps [.read,.jump]⟩
  | n+1,f,l =>
    let t := tags n (fun i => f i.succ) (match f 0 with | none => l | some x => x::l)
    ⟨t.result,t.time+steps [.read,.jump,.read,.read,.jump,.write,.write,.add]⟩

theorem tags_exact (f : Fin n → Option A) (l : List A) :
    tags n f l = ⟨(List.finRange n).reverse.filterMap f ++ l,2+8*n⟩ := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [tags,ih,List.finRange_succ]
    cases e : f 0 <;> simp [e,List.filterMap_map,Function.comp_def,steps] <;> omega

end FastLDMI.Audit.Sites
