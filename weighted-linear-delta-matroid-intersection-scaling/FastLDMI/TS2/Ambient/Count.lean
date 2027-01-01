import FastLDMI.TS2.Ambient.Collect

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Ambient

open Small Isle Pulse Compress
variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {A : Type} {n : ℕ} {m : V → V} {e : U → V} {l : List V}


def number (v : Layout V) (l : List V) (m : V → V) := do
  let z ← fill v fun _ => ref 0
  roll l (Pulse.read m) z Slate.grow

theorem number_val (v : Layout V) (n : l.Nodup) :
    (number v l m).val = Slate.size l.toFinset m := by
  simp only [number,bind_val,fill_val,ref_val,roll_val,Pulse.read]
  induction l with
  | nil => ext i;simp [Slate.size,part]
  | cons i l ih =>
    obtain ⟨a,w⟩ := List.nodup_cons.mp n
    rw [List.foldr_cons,ih w]
    funext j
    by_cases e : j = m i
    · subst j
      simp only [Slate.grow,bind_val,Pulse.read,plus,Pulse.put,Function.update_self,Slate.size]
      rw [List.toFinset_cons,part,part,filter_insert,if_pos rfl,card_insert_of_notMem]
      exact fun g => a (List.mem_toFinset.mp (mem_filter.mp g).1)
    simp only [Slate.grow,bind_val,Pulse.read,plus,Pulse.put,Function.update_of_ne e,Slate.size]
    rw [List.toFinset_cons,part,part,filter_insert,if_neg (Ne.symm e)]

theorem number_time (v : Layout V) (l : List V) (m : V → V) :
    (number v l m).time ≤ 10+v.len*9+l.length*21 := by
  have z := fill_le v (p:=fun _ => ref (0:ℕ)) (n:=1) (fun _ => le_rfl)
  have v' := roll_le (n:=3) (m:=12) l (p:=Pulse.read m) (fill v (fun _ => ref 0)).val Slate.grow
    (fun _ => le_rfl) (fun _ _ => le_rfl)
  simp only [number,bind_time]
  omega

def children (v : Layout V) (C : Finset V) (m : V → V) := do
  let b ← mask v fun i => do
    let c ← bit C i
    let j ← Pulse.read m i
    let t ← equal v j i
    Pulse.both c t
  collect v b

theorem children_ok (v : Layout V) (C : Finset V) (m : V → V) :
    (children v C m).Ensures (fun l => l.Nodup ∧ l.toFinset = sons C m) (10+v.len*54) := by
  unfold children
  apply Ensures.mono
  · apply Pulse.fixed (x:=sons C m)
    · ext i;simp [mask_val,Pulse.both_val,bit,equal_val,Pulse.read]
    · apply mask_le v (n:=15)
      intro i;simp only [bind_time,bit,equal,Pulse.equal,Pulse.read,Pulse.both,test_time,ref_time,ite_self];decide
    exact collected _ _
  ring_nf;omega


def index (v : Layout V) (a : Axis U) (e : U → V) (b : U) := do
  let x ← fill v fun _ => ref b
  let y ← tab a ref
  Spoke.scatter a e x y

theorem index_ok (v : Layout V) (a : Axis U) (t : Function.Injective e) (b : U) :
    (index v a e b).Ensures (fun ind => Function.LeftInverse ind e) (15+v.len*9+a.len*27) := by
  unfold index
  apply Ensures.mono
  · apply after_time (fill_le v (n:=1) fun _ => le_rfl)
    apply after_time (tab_le a (n:=1) fun _ => le_rfl)
    exact (Spoke.scatter_ok a t _ _).post fun _ z => z.1
  ring_nf;omega


end Ambient

end
end FastLDMI.TS2
