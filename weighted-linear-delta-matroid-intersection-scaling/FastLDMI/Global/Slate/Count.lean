import FastLDMI.Global.Depot.Pool

/-! # Collecting sons and counting every child size in one scan -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Slate
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r w : W}
    {φ : V → K}  {u : Record U K} 
    {a : Axis U} {ω : Axis W} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} 
    {J F : Matrix U U K}  {n : ℕ}


     {B' : Finset V} {l₀ : ℤ} {j' : V} {k₀ : ℕ}
    {d : Depot.Grid V W} {t₀ : ℕ} {pool : List W} {r₀ : W → V}


theorem collected (v : Axis V) (C : Finset V) :
    (Pulse.collect v C).Ensures (fun l => l.Nodup ∧ l.toFinset = C) (3+v.len*27) := by
  refine ⟨?_,collect_le _ _⟩
  rw [collect_val]
  refine ⟨v.nodup.filter _,?_⟩
  ext i;simp [v.contains]

def size (C : Finset V) (m : V → V) := fun i => (part C m i).card

def grow (i : V) (x : V → ℕ) := do
  let y ← Pulse.read x i
  let v ← plus y 1
  Pulse.put x i v

def number (v : Axis V) (l : List V) (m : V → V) := do
  let z ← tab v fun _ => ref 0
  roll l (Pulse.read m) z grow

theorem number_val (v : Axis V) (n : l.Nodup) :
    (number v l m).val = size l.toFinset m := by
  simp only [number,bind_val,tab_val,ref_val,roll_val,Pulse.read]
  induction l with
  | nil => ext i;simp [size,part]
  | cons i l ih =>
    obtain ⟨a,w⟩ := List.nodup_cons.mp n
    rw [List.foldr_cons,ih w]
    funext j
    by_cases e : j = m i
    · subst j
      simp only [grow,bind_val,Pulse.read,plus,Pulse.put,Function.update_self,size]
      rw [List.toFinset_cons,part,part,filter_insert,if_pos rfl,card_insert_of_notMem]
      exact fun g => a (List.mem_toFinset.mp (mem_filter.mp g).1)
    simp only [grow,bind_val,Pulse.read,plus,Pulse.put,Function.update_of_ne e,size]
    rw [List.toFinset_cons,part,part,filter_insert,if_neg (Ne.symm e)]

theorem number_time (v : Axis V) (l : List V) (m : V → V) :
    (number v l m).time ≤ 8+v.len*5+l.length*21 := by
  have z := tab_le v (p:=fun _ => ref (0:ℕ)) (n:=1) (fun _ => le_rfl)
  have v' := roll_le (n:=3) (m:=12) l (p:=Pulse.read m) (tab v (fun _ => ref 0)).val grow
    (fun _ => le_rfl) (fun _ _ => le_rfl)
  simp only [number,bind_time]
  omega

def children (v : Axis V) (C : Finset V) (m : V → V) := do
  let b ← Pulse.mask v fun i => do
    let c ← bit C i
    let j ← Pulse.read m i
    let t ← equal v j i
    Pulse.both c t
  Pulse.collect v b

theorem children_ok (v : Axis V) (C : Finset V) (m : V → V) :
    (children v C m).Ensures (fun l => l.Nodup ∧ l.toFinset = sons C m) (8+v.len*46) := by
  unfold children
  apply Ensures.mono
  · apply Pulse.fixed (x:=sons C m)
    · ext i;simp [mask_val,Pulse.both_val,bit,equal,Pulse.read]
    · apply mask_le v (n:=15)
      intro i;simp only [bind_time,bit,equal,Pulse.read,Pulse.both,test_time,ref_time,ite_self];decide
    exact collected _ _
  ring_nf;omega

end
end FastLDMI.Global.Slate
