import FastLDMI.Tier.Install.Place

/-! # Shared read-only snapshots and a single pass per updated array -/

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


def names (r : Axis V) (m : V → V) (D : Finset V) (h : V) :=
  tab r fun i => do
    let s ← bit D i
    test s (fun _ => ref h) (fun _ => read m i)

def prices (r : Axis V) (q : V → ℤ) (D : Finset V) (h : V) (l : ℤ) :=
  tab r fun i => do
    let s ← bit D i
    let a ← read q i
    test s (fun _ => do
      let u ← equal r i h
      test u (fun _ => intAdd a l) (fun _ => intSub a l)) (fun _ => ref a)

def trees (r : Axis V) (c : V → Twig V K) (h : V) (u : Twig V K) :=
  tab r fun i => do
    let s ← equal r i h
    test s (fun _ => ref u) (fun _ => read c i)

def vector (r : Axis V) (e : V ≃ Fin m) (p : Fin m → K) :=
  tab r fun i => do
    let a ← read e i
    read p a

omit [Fintype V]

theorem names_val (r : Axis V) (m : V → V) (D : Finset V) (h : V) :
    (names r m D h).val = fun i => if i ∈ D then h else m i := by
  ext i; simp [names,tab_val,bit,test_val,Pulse.read]

theorem prices_val (r : Axis V) (q : V → ℤ) (D : Finset V) (h : V) (l : ℤ) :
    (prices r q D h l).val = fun i => if i ∈ D then Polar.grow q h l i else q i := by
  ext i; simp [prices,tab_val,bit,test_val,Pulse.read,Polar.grow,equal,intAdd,intSub]

theorem trees_val (r : Axis V) (c : V → Twig V K) (h : V) (u : Twig V K) :
    (trees r c h u).val = Function.update c h u := by
  ext i; simp [trees,tab_val,equal,test_val,Pulse.read,Function.update_apply]

omit [DecidableEq V] in
theorem vector_val (r : Axis V) (e : V ≃ Fin m) (p : Fin m → K) :
    (vector r e p).val = p ∘ e := rfl

theorem names_time (r : Axis V) (m : V → V) (D : Finset V) (h : V) :
    (names r m D h).time ≤ 4+r.len*16 := by
  apply tab_le r (n:=12); intro i
  simp only [bind_time,Pulse.bit,Pulse.read,test_time,ref_time]
  split <;> decide

theorem prices_time (r : Axis V) (q : V → ℤ) (D : Finset V) (h : V) (l : ℤ) :
    (prices r q D h l).time ≤ 4+r.len*24 := by
  apply tab_le r (n:=20); intro i
  simp only [bind_time,Pulse.bit,Pulse.read,test_time,ref_time,equal,intAdd,intSub]
  split_ifs <;> decide

theorem trees_time (r : Axis V) (c : V → Twig V K) (h : V) (u : Twig V K) :
    (trees r c h u).time ≤ 4+r.len*16 := by
  apply tab_le r (n:=12); intro i
  simp only [bind_time,equal,Pulse.read,test_time,ref_time]
  split <;> decide

omit [DecidableEq V] in
theorem vector_time (r : Axis V) (e : V ≃ Fin m) (p : Fin m → K) :
    (vector r e p).time ≤ 4+r.len*11 := tab_le r (n:=7) fun _ => le_rfl


end
end FastLDMI.Tier.Install
