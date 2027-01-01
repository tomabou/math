import FastLDMI.Redo.Solve

/-! # The adaptive solver receives rows in the new leaf coordinates -/
open Matrix Finset LDMI
namespace FastLDMI.Redo
open Polar Arbor Unroll Replay Response MM MM.Schur TimeSplit Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {n k : ℕ}
  {P Q : Arbor.Input V K} {D : Finset V} {s : Fin k → Event V K}
  {w : Path P D s}

structure Inputs (K : Type) (k n : ℕ) where
  rows : Rect K k n
  zones : Zones k n
  lengths : Fin k → ℤ
  prices : Fin n → ℤ
  matrix : Sq K n

def lens (s : Fin k → Event V K) :=
  tab (slots k) fun i => do
    let a ← read s i
    ref a.len

def reorder (p : Fin n → V) (q : V → ℤ) :=
  tab (slots n) fun i => do
    let j ← read p i
    read q j

omit [DecidableEq V] [Fintype V] [Field K] in
theorem lens_time (s : Fin k → Event V K) :
    (lens s).time ≤ 4+k*9 := by
  refine (tab_le (slots k) (n:=5) ?_).trans (by rw [slots_len])
  exact fun _ => le_rfl

omit [DecidableEq V] [Fintype V] in
theorem reorder_time (p : Fin n → V) (q : V → ℤ) :
    (reorder p q).time ≤ 4+n*11 := by
  refine (tab_le (slots n) (n:=7) ?_).trans (by rw [slots_len])
  exact fun _ => le_rfl

def feed (d : Axis V) (e : V ≃ Fin n) (p : V → V) (b : Ground.Code.Base V K)
    (s : Fin k → Event V K) (R : Matrix (Fin k) V K) :=
  do
  let f ← ref e.symm
  let U ← ref b.inverse
  let B ← ref b.matrix
  let y ← ref b.stripe
  let q ← ref y.q
  let Y ← Ground.Code.right d (slots k) p R U
  let X ← packRows f Y
  let Z ← zones f s
  let L ← lens s
  let T ← reorder f q
  let M ← reindex (slots n) f B
  ref (Inputs.mk X Z L T M)

theorem feed_time (d : Axis V) (e : V ≃ Fin n) (p : V → V) (b : Ground.Code.Base V K)
    (s : Fin k → Event V K) (R : Matrix (Fin k) V K) (c : k ≤ n) :
    (feed d e p b s R).time ≤ 300*(n+1)^2 := by
  have t := Ground.Code.right_time d (slots k) p R b.inverse
  have a := packRows_le e.symm (Ground.Code.right d (slots k) p R b.inverse).val
  have y := zones_time e.symm s
  have z := lens_time s
  have l := reorder_time e.symm b.stripe.q
  have r := reindex_le (slots n) e.symm b.matrix
  simp only [feed,bind_time,ref_time,ref_val,size d e,slots_len] at *
  nlinarith [Nat.mul_le_mul_right n c]

def base (w : Path P D s) (Q : Arbor.Input V K) : Ground.Code.Base V K :=
  ⟨w.L 0,Response.first w,(Response.first w)⁻¹,
    Table.inBasis (Response.first w) (-Q.mat),began w Q⟩

def inputs (w : Path P D s) (Q : Arbor.Input V K) (e : V ≃ Fin n) (R : Matrix (Fin k) V K) :
    Inputs K k n :=
  ⟨send e R (Response.first w)⁻¹,limits e s,lengths s,initial w e,origin w Q e⟩

theorem feed_val (d : Axis V) (e : V ≃ Fin n) (r : Switch P Q D)
    (w : Path P D s) (R : Matrix (Fin k) V K) :
    (feed d e P.mate (base w Q) s R).val = inputs w Q e R := by
  have a := leaves w r
  have b : LocalTo (w.x 0).m ((base w Q).inverse) := a.block.inv
  simp only [feed,bind_val,ref_val,Ground.Code.right_val d (slots k) a.tiny b,
    packRows_val,zones_val,reindex_val]
  rfl

end
end FastLDMI.Redo
