import FastLDMI.Tier.Install.Pair

/-! # Splicing the ordinary leaves and the sealed branches into a new array -/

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


def branch (R B : Matrix V V K) (a : V → Twig V K)
    (x : Traverse.State V K) (i : V) : Pulse (Twig V K) := do
  let m ← ref x.m
  let h ← read m i
  let y ← ref x.nodes
  let t ← read y h
  let z ← eval (K:=K) (.atom .unpack) t
  view z (fun _ => ref .point) fun p =>
    view p (fun _ => do
      let L ← ref R
      let J ← ref B
      ref (.pair L J)) (fun _ => read a i)

def pack (r : Axis V) (m : V → V) (D : Finset V) (x : Traverse.State V K)
    (B : Matrix V V K) (a : V → Twig V K) := do
  let R ← pairs r m D x
  tab r (branch R B a x)

omit [Fintype V] [DecidableEq V] in
theorem branch_spec (R B : Matrix V V K) (a : V → Twig V K)
    (x : Traverse.State V K) (i : V) :
    (branch R B a x i).val = replacement R B a i (x.nodes (x.m i)) ∧
    (branch R B a x i).time ≤ 64 := by
  simp only [branch,bind_time,bind_val,ref_val,ref_time,Pulse.read,eval]
  cases x.nodes (x.m i) <;>
    simp [Micro.Code.time,Micro.Atom.time,view,unpack,Sum.elim,replacement,Pulse.read]

omit [Fintype V] in
theorem pack_val (r : Axis V) (m : V → V) (D : Finset V) (x : Traverse.State V K)
    (B : Matrix V V K) (a : V → Twig V K) :
    (pack r m D x B a).val = Rewrite.leaves m D x B a := by
  funext i
  rw [pack,bind_val,pairs_val,tab_val]
  exact (branch_spec ..).1

omit [Fintype V] in
theorem pack_time (r : Axis V) (m : V → V) (D : Finset V) (x : Traverse.State V K)
    (B : Matrix V V K) (a : V → Twig V K) :
    (pack r m D x B a).time ≤ 240*(r.len+1)^2 := by
  rw [pack,bind_time]
  exact (Nat.add_le_add (Nat.add_le_add_right (pairs_time ..) _)
    (tab_le r (fun i => (branch_spec _ _ _ _ i).2))).trans (by nlinarith)

def directory (r : Axis V) (x : Traverse.State V K) (θ : V → V) (B : Matrix V V K) := do
  let m ← ref x.m
  let t ← roots r x
  let u ← ref x.nodes
  let y ← ref x.bank
  let b ← tab r (fun _ => ref y)
  let q ← ref x.q
  let a ← ref θ
  let h ← ref B
  let z ← ref (Batch.Deck.mk m t u b q a h)
  Inventory.renew r z

theorem directory_val (r : Axis V) (x : Traverse.State V K) (θ : V → V) (B : Matrix V V K) :
    (directory r x θ B).val = (bin r x θ B,held r x θ B) := by
  simp only [directory,bind_val,ref_val,roots_val,tab_val]
  rfl

theorem directory_time (r : Axis V) (x : Traverse.State V K) (θ : V → V) (B : Matrix V V K) :
    (directory r x θ B).time ≤ 2400*(r.len+1)^2 := by
  simp only [directory,bind_time,bind_val,ref_val,ref_time,roots_val,tab_val]
  have b := tab_le r (p:=fun _ => ref x.bank) (n:=1) (fun _ => le_rfl)
  have p := roots_time r x
  have y := Inventory.renew_time r (layer x θ B)
  unfold layer at y
  nlinarith

end
end FastLDMI.Tier.Install
