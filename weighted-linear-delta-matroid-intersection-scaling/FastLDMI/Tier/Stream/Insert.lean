import FastLDMI.Tier.Stream.Write

/-! # Batched insertion of cross-child contacts -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Stream
open Polar Arbor Traverse Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ} {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}
  {es : List (Entry V K)}

open MM MM.Schur Polar.Frontier
variable {m n k H : ℕ} {e : V ≃ Fin m} {u w : Fin n}
  {G : Sq K (m+n)} {xs ys : Material.Program K (m+n)}

open Material


def insertAll (r : Axis V) (e : V ≃ Fin m) (s : Entry V K)
    (tail : Program K (m+n)) := do
  let f ← members r s
  let d ← leaders r s
  build r.indices (writeRow r e s f d) tail

omit [Fintype V] in
theorem insertAll_val (r : Axis V) (e : V ≃ Fin m) (s : Entry V K)
    (tail : Program K (m+n)) :
    (insertAll r e s tail).val = drops r n e s ++ tail := by
  rw [insertAll,bind_val,bind_val,
    build_val _ _ _ (fun i => ((row r s i).map (patch n e s i)).map Instruction.add)
      (fun i _ l => writeRow_val r e s i l),map_flat,drops,block]

theorem insertAll_time (r : Axis V) (e : V ≃ Fin m) (s : Entry V K)
    (tail : Program K (m+n)) :
    (insertAll r e s tail).time ≤ 224*(r.len+1+pairs r s) := by
  have a := members_time r s
  have b := leaders_time r s
  have p := build_time r.indices (writeRow r e s (axes r s) (kids r s)) tail
    (fun i => (row r s i).length) (b:=48) (α:=100) (fun i _ l => writeRow_time r e s i l)
  have k : r.indices.toFinset = univ := by ext; simp [r.contains]
  rw [← List.sum_toFinset _ r.nodup,k,← Axis.len] at p
  rw [insertAll,bind_time,bind_time,pairs]
  unfold kids axes at p
  omega

end
end FastLDMI.Tier.Stream
