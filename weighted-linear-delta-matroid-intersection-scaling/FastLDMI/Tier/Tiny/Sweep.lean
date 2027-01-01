import FastLDMI.Tier.Tiny.Clone

/-! # A single pass over the enumeration with no hidden selection -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}

variable {δ : ℤ} {w w' : Work V K} {R : Matrix V V K} {l : List V}
    {E : Matrix (V ⊕ V) V K} {g : V → V} {S : Finset V}

variable {alg : FastLDMI.Small.Patch V (V ⊕ V) K} {t : ℕ}


open Pulse

theorem variable_walk {U : Type} {R : Finset V → U → Prop}
    {p : U → V → Pulse U} {b : V → ℕ} {a : U}
    (step : ∀ S i y, i ∉ S → R S y → (p y i).Ensures (R (insert i S)) (b i))
    (q : l.Nodup) (d : ∀ i ∈ l, i ∉ S) (h : R S a) :
    (walk p a l).Ensures (R (l.toFinset ∪ S))
      (3+∑ i ∈ l.toFinset, (b i+7)) := by
  induction l generalizing S a with
  | nil =>
    simp only [List.toFinset_nil,empty_union,Finset.sum_empty]
    exact ⟨h,le_rfl⟩
  | cons i l ih =>
    obtain ⟨k,v⟩ := List.nodup_cons.mp q
    have z := step S i a (d _ List.mem_cons_self) h
    have o := ih (S:=insert i S) v (fun j u e => by
      rcases mem_insert.mp e with rfl|b
      · exact k u
      exact d j (List.mem_cons_of_mem _ u) b) z.1
    have y : insert i l.toFinset ∪ S = l.toFinset ∪ insert i S := by
      ext; simp
    rw [List.toFinset_cons,y,sum_insert (by simpa using k)]
    simp only [Ensures,walk,bind_time,bind_val,ref_time,ref_val]
    exact ⟨o.1,by have := o.2; have := z.2; omega⟩

def sweep (alg : FastLDMI.Small.Patch V (V ⊕ V) K) (r : Axis V) (u : Axis (V ⊕ V))
    (x : Store V K) (D J : Finset V) (mate : V → V) (p q : V → ℤ)
    (X B : Matrix V V K) := do
  let y ← clone r x
  let z ← ref (Work.mk y X B)
  let l ← ref r.indices
  walk (process alg r u x D J mate p q) z l

theorem Valid.sweep_ok {r : Axis V} {u : Axis (V ⊕ V)}
    (v : Valid alg t n m r u δ P Q Y x L D J X) (B : Matrix V V K) :
    (sweep alg r u x D J P.mate P.pay Q.pay X B).Ensures
      (Stable m δ Q Y x L J X B univ) (cap t n m D.card) := by
  have all : r.indices.toFinset = univ := by ext; simp [r.contains]
  have f : Stable m δ Q Y x L J X B ∅ (Work.mk x X B) := ⟨_,_,Tiny.start v.start X B⟩
  have a := variable_walk (b:=allowance t n m D x.m)
    (p:=process alg r u x D J P.mate P.pay Q.pay)
    (fun _ _ _ h => v.one h) r.nodup (fun _ _ => notMem_empty _) f
  rw [all,union_empty] at a
  simp only [sweep,Ensures,bind_val,ref_val,bind_time,ref_time,clone_val r x v.start.zero]
  refine ⟨a.1,?_⟩
  have b := allowance_bound (t:=t) (m:=m) (r.length_eq.symm.le.trans v.width) x.m D
  have q := clone_time r x v.width
  have := a.2; omega

end
end FastLDMI.Tier.Tiny
