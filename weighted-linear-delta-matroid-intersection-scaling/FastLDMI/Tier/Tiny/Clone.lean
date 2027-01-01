import FastLDMI.Tier.Tiny.Sum

/-! # Disjoint output arrays for the root scan -/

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

def copyColumn {F : Type} (r : Axis V) (v : V → F) :=
  tab r fun i => Pulse.read v i

theorem copyColumn_time {F : Type} (r : Axis V) (v : V → F) :
    (copyColumn r v).time ≤ 4+r.len*7 :=
  tab_le r (n:=3) (fun _ => le_rfl)

def clone (r : Axis V) (x : Store V K) := do
  let m ← ref x.m
  let a ← copyColumn r m
  let q ← ref x.q
  let b ← copyColumn r q
  let t ← ref x.nodes
  let y ← copyColumn r t
  let X ← fill r r (fun _ _ => ref (0 : K))
  let z ← ref (Bed.mk a b X)
  ref (Store.mk z y)

theorem clone_val (r : Axis V) (x : Store V K) (w : x.B = 0) :
    (clone r x).val = x := by
  change Store.mk ⟨x.m,x.q,0⟩ x.nodes = _
  rw [← w]

theorem clone_time (r : Axis V) (x : Store V K) (v : r.len ≤ n) :
    (clone r x).time ≤ 100*(n+1)^2 := by
  have a := copyColumn_time r x.m
  have b := copyColumn_time r x.q
  have c := copyColumn_time r x.nodes
  have d := fill_time r r (p:=fun _ _ => ref (0:K)) (n:=1) (fun _ _ => le_rfl)
  simp only [clone,bind_time,ref_time,ref_val]
  linarith [Nat.mul_le_mul v v,Nat.zero_le (n*n)]

end
end FastLDMI.Tier.Tiny
