import FastLDMI.Tier.Install.Arrays

/-! # One positive edge in the upward replay -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Pulse Rewrite Traverse Sectional MM MM.Schur
noncomputable section
variable {V I K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k : ℕ} {r : Axis V} {e : V ≃ Fin m} {i j h : V}
  {M B J L : Matrix V V K} {P : Book V K} {U : Store V K}
  {x : Traverse.State V K} {D : Finset V} {T : Finset (Fin m)} {θ : V → V}
  {F : Stream.Jobs V K k} {v : Reform.Archive K k m} {α : Fin k}
  {z : Bin V K} {b : Bed V K} {c : V → Twig V K}


def replace (r : Axis V) (e : V ≃ Fin m) (F : Stream.Jobs V K k)
    (v : Reform.Archive K k m) (A : Matrix V V K) (α : Fin k)
    (u : Store V K) : Pulse (Store V K) := do
  let t ← read F α
  let f ← ref t.item
  let l ← ref f.len
  let d ← ref f.scope
  let y ← ref v.plan
  let a ← ref y.step
  let s ← read a α
  let j ← ref s.hub
  let g ← ref e.symm
  let h ← read g j
  let b ← ref s.norm
  let p ← vector r e b
  let B ← ref u.toBed
  let c ← ref u.nodes
  let t ← ref (Twig.fork l p B c)
  let m ← ref B.m
  let q ← ref B.q
  let M ← names r m d h
  let Q ← prices r q d h l
  let H ← View.attach M A
  let W ← trees r c h t
  let R ← ref (Bed.mk M Q H)
  ref (Store.mk R W)

omit [Fintype V]

theorem replace_val (r : Axis V) (e : V ≃ Fin m) (F : Stream.Jobs V K k)
    (v : Reform.Archive K k m) (α : Fin k) (u : Store V K) :
    (replace r e F v (v.log.contacts.submatrix e e) α u).val = splice e F v α u := by
  simp only [replace,bind_val,ref_val,Pulse.read,vector_val,names_val,prices_val,
    View.attach_val,trees_val]
  rfl

theorem replace_time (r : Axis V) (e : V ≃ Fin m) (F : Stream.Jobs V K k)
    (v : Reform.Archive K k m) (A : Matrix V V K) (α : Fin k) (u : Store V K) :
    (replace r e F v A α u).time ≤ 128*(r.len+1) := by
  simp only [replace,bind_val,bind_time,ref_val,ref_time,Pulse.read,View.attach_time,vector_val]
  have a := vector_time r e (v.plan.step α).norm
  have m := names_time r u.m (F α).item.scope (center e v α)
  have p := prices_time r u.q (F α).item.scope (center e v α) (F α).item.len
  have t := trees_time r u.nodes (center e v α) (node e F v α u)
  unfold node Rewrite.row at t
  unfold center at m p t
  omega


end
end FastLDMI.Tier.Install
