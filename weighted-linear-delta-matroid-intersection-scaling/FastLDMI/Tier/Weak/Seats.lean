import FastLDMI.Tier.Weak.Lower
import FastLDMI.Tier.Tiny.Quote

/-! # Assigning distinct terminal seats to the ordinary coordinates -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Weak
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}


open Pulse

def deal (v : Axis V) : List V → List V → Pulse (V → V)
  | [],_ => do
    let _ ← ref false
    tab v ref
  | _::_,[] => do
    let _ ← ref true
    let _ ← ref false
    tab v ref
  | i::l,j::r => do
    let _ ← ref true
    let _ ← ref true
    let a ← ref i
    let b ← ref j
    let _ ← ref l
    let _ ← ref r
    let f ← deal v l r
    let g ← Pulse.put f a b
    Pulse.put g b a

theorem deal_time (v : Axis V) (l r : List V) :
    (deal v l r).time ≤ 8+v.len*5+l.length*22 := by
  have a := tab_le v (p:=ref) (n:=1) (fun _ => le_rfl)
  rw [show 1+4=5 from rfl] at a
  induction l generalizing r with
  | nil => simp only [deal,bind_time,ref_time,List.length_nil];omega
  | cons i l ih =>
    cases r with
    | nil => simp only [deal,bind_time,ref_time,List.length_cons];omega
    | cons j r =>
      simp only [deal,bind_time,bind_val,ref_time,ref_val,Pulse.put,List.length_cons]
      have := ih r; omega

structure Fits (l r : List V) (f : V → V) : Prop where
  inverse : Function.Involutive f
  moved : ∀ i ∈ l, f i ∈ r
  other : ∀ i, i ∉ l → i ∉ r → f i = i

theorem put_both {f : V → V} (a : Function.Involutive f)
    (b : f i = i) (c : f j = j) (d : i ≠ j) :
    Function.Involutive (Function.update (Function.update f i j) j i) := by
  let u := Function.update (Function.update f i j) j i
  have t₀ : u i = j := by unfold u; rw [Function.update_of_ne d,Function.update_self]
  have t₁ : u j = i := by unfold u; rw [Function.update_self]
  intro k
  by_cases h : k = i
  · subst k; exact (congrArg u t₀).trans t₁
  by_cases y : k = j
  · subst k; exact (congrArg u t₁).trans t₀
  have u : f k ≠ i := fun p => h (a.injective (p.trans b.symm))
  have w : f k ≠ j := fun p => y (a.injective (p.trans c.symm))
  simp [Function.update_of_ne,h,y,u,w,a k]

theorem deal_fits (v : Axis V) {l r : List V} (u : l.Nodup) (w : r.Nodup)
    (d : ∀ i ∈ l, i ∉ r) (e : l.length ≤ r.length) : Fits l r (deal v l r).val := by
  induction l generalizing r with
  | nil => exact ⟨fun i => rfl,by simp,fun _ _ _ => rfl⟩
  | cons i l ih =>
    cases r with
    | nil => simp at e
    | cons j r =>
      obtain ⟨a,x⟩ := List.nodup_cons.mp u
      obtain ⟨b,y⟩ := List.nodup_cons.mp w
      have q := d i List.mem_cons_self
      have k : i ≠ j := fun t => q (List.mem_cons.mpr (.inl t))
      have o : j ∉ l := fun p => d _ (List.mem_cons_of_mem i p) List.mem_cons_self
      have f := ih x y
        (fun t p h => d t (List.mem_cons_of_mem i p) (List.mem_cons_of_mem j h))
        (by simpa using e)
      have l₁ := f.other i a (fun h => q (List.mem_cons_of_mem j h))
      have r₁ := f.other j o b
      simp only [deal,bind_val,ref_val,Pulse.put]
      refine ⟨put_both f.inverse l₁ r₁ k,?_,?_⟩
      · intro t p
        rcases List.mem_cons.mp p with rfl|p
        · simp only [Function.update_of_ne k,Function.update_self,List.mem_cons_self]
        have m : t ≠ i := fun t => a (t ▸ p)
        have n : t ≠ j := fun t => o (t ▸ p)
        simp [Function.update_of_ne,m,n,f.moved _ p]
      intro t p q
      simp only [List.mem_cons,not_or] at p q
      simp [Function.update_of_ne,p.1,q.1,f.other t p.2 q.2]

end
end FastLDMI.Tier.Weak
