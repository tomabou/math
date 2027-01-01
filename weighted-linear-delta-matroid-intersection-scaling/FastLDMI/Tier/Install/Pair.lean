import FastLDMI.Tier.Install.View

/-! # The pair cells are computed by scalar field operations -/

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

variable [DecidableEq K]


def dualEntry (r : Axis V) (g : V → V) (A : Matrix V V K) (i j : V) := do
  let h ← read g i
  let a ← Pulse.cell A i i
  let b ← Pulse.cell A i h
  let c ← Pulse.cell A h i
  let d ← Pulse.cell A h h
  let s ← fmul a d
  let t ← fmul b c
  let u ← fsub s t
  let v ← finv u
  let z ← equal r i j
  let w ← test z (fun _ => ref d) (fun _ => do
    let m ← Pulse.cell A j i
    fneg m)
  fmul w v

def update (r : Axis V) (g : V → V) (D : Finset V) (h : V)
    (A : Matrix V V K) (i j : V) : Pulse K := do
  let b ← bit D h
  test b (fun _ => dualEntry r g A i j) (fun _ => Pulse.cell A i j)

def evalPair (r : Axis V) (g : V → V) (D : Finset V) (x : Traverse.State V K) (i j : V) :
    Pulse K := do
  let m ← ref x.m
  let h ← read m i
  let q ← ref x.nodes
  let y ← read q h
  let u ← eval (K:=K) (.atom .unpack) y
  view u (fun _ => ref 0) fun p =>
    view p (fun z => do
      let A ← fst z
      update r g D h A i j) (fun _ => ref 0)

def pairs (r : Axis V) (g : V → V) (D : Finset V) (x : Traverse.State V K) :=
  Pulse.fill r r (evalPair r g D x)

omit [Fintype V]

theorem dualEntry_val (r : Axis V) (g : V → V) (A : Matrix V V K) (i j : V) :
    (dualEntry r g A i j).val = invPair g A i j := by
  simp [dualEntry,Pulse.read,finv_val,test_val,equal,fmul,fsub,fneg,invPair,
    adj,denominator,div_eq_mul_inv]

theorem dualEntry_time (r : Axis V) (g : V → V) (A : Matrix V V K) (i j : V) :
    (dualEntry r g A i j).time ≤ 88 := by
  have t := finv_le (denominator g A i)
  simp only [dualEntry,bind_time,bind_val,Pulse.read,cell_time,cell_val,fmul,fsub,
    fneg,equal,test_time,ref_time]
  unfold denominator at t
  split <;> omega

theorem update_val (r : Axis V) (g : V → V) (D : Finset V) (h : V)
    (A : Matrix V V K) (i j : V) :
    (update r g D h A i j).val = Selected.revised g D h A i j := by
  simp [update,bit,test_val,dualEntry_val,Selected.revised]; split <;> rfl

theorem update_time (r : Axis V) (g : V → V) (D : Finset V) (h : V)
    (A : Matrix V V K) (i j : V) :
    (update r g D h A i j).time ≤ 96 := by
  simp only [update,bit,bind_time,test_time,cell_time]
  have := dualEntry_time r g A i j
  split <;> omega

theorem evalPair_val (r : Axis V) (g : V → V) (D : Finset V) (x : Traverse.State V K)
    (i j : V) : (evalPair r g D x i j).val = updatedRows g D x i j := by
  simp only [evalPair,bind_val,ref_val,Pulse.read,eval,updatedRows,of_apply]
  cases x.nodes (x.m i) <;> simp [view,unpack,Sum.elim,Pulse.fst,update_val]

theorem evalPair_time (r : Axis V) (g : V → V) (D : Finset V) (x : Traverse.State V K)
    (i j : V) : (evalPair r g D x i j).time ≤ 150 := by
  simp only [evalPair,bind_time,bind_val,ref_val,ref_time,Pulse.read,eval]
  cases x.nodes (x.m i) with
  | pair A J =>
    have w := update_time r g D (x.m i) A i j
    simp [Micro.Code.time,Micro.Atom.time,view,unpack,Sum.elim,Pulse.fst]; omega
  | point | fork => simp [Micro.Code.time,Micro.Atom.time,view,unpack,Sum.elim]

theorem pairs_val (r : Axis V) (g : V → V) (D : Finset V) (x : Traverse.State V K) :
    (pairs r g D x).val = updatedRows g D x := by
  ext; simp [pairs,fill_val,evalPair_val]

theorem pairs_time (r : Axis V) (g : V → V) (D : Finset V) (x : Traverse.State V K) :
    (pairs r g D x).time ≤ 164*(r.len+1)^2 :=
  (fill_time r r (evalPair_time r g D x)).trans (by nlinarith)

end
end FastLDMI.Tier.Install
