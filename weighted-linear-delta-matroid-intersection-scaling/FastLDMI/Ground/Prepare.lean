import FastLDMI.Ground.Product

/-! # Computing the initial state and all leaf matrices for the two sweeps -/
open Matrix Finset LDMI
namespace FastLDMI.Ground.Code
open Polar Arbor Unroll Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
  {P Q : Input V K} {D : Finset V} {x : Stripe V K} {L : Matrix V V K}

def prices (d : Axis V) (D : Finset V) (q : V → ℤ) :=
  tab d fun i => do
    let p ← read q i
    let b ← bit D i
    test b (fun _ => intNeg p) (fun _ => ref p)

theorem prices_time (d : Axis V) (D : Finset V) (q : V → ℤ) :
    (prices d D q).time ≤ 4+d.len*16 := by
  apply tab_le (n:=12)
  intro i
  simp only [bind_time,Pulse.read,bit,test_time,intNeg,ref_time]; split <;> decide

theorem prices_val (d : Axis V) (D : Finset V) (q : V → ℤ) :
    (prices d D q).val = flipPrice q D := by
  simp only [prices,tab_val,bind_val,Pulse.read,bit,test_val,intNeg,ref_val,
    decide_eq_true_eq]; rfl

def nodes (d : Axis V) (p : V → V) (N A : Matrix V V K) :=
  tab d fun i => do
    let j ← read p i
    let b ← equal d j i
    test b (fun _ => ref Twig.point) fun _ => do
      let a ← Pulse.join N A
      eval (K:=K) (.atom .leaf) a

theorem nodes_time (d : Axis V) (p : V → V) (N A : Matrix V V K) :
    (nodes d p N A).time ≤ 4+d.len*28 := by
  apply tab_le (n:=24)
  intro i
  simp only [bind_time,Pulse.read,equal,test_time,ref_time,Pulse.join,eval,
    Micro.Code.time,Micro.Atom.time]
  split <;> decide

structure Base (V K : Type) where
  old : Matrix V V K
  basis : Matrix V V K
  inverse : Matrix V V K
  matrix : Matrix V V K
  stripe : Stripe V K

def prepare (d : Axis V) (p : V → V) (A : Matrix V V K) (D : Finset V) (x : Stripe V K) :=
  do
  let L ← sheet d x
  let R ← inv d p L
  let N ← turned d D L R
  let U ← inv d p N
  let B ← basis d p U A
  let q ← ref x.q
  let e ← prices d D q
  let f ← nodes d p N B
  let m ← ref x.m
  let y ← ref (Stripe.mk m e f)
  ref (Base.mk L N U B y)

theorem prepare_val [Fintype V] (d : Axis V) (h : Leaves P Q D x L) :
    (prepare d P.mate Q.mat D x).val = Base.mk L (Ground.turn D L) (Ground.turn D L)⁻¹
      (Table.inBasis (Ground.turn D L) (-Q.mat)) (bottom P Q D x L) := by
  simp only [prepare,bind_val,ref_val,sheet_val d h.valid h.finished,
    inv_val d h.tiny h.unit h.valid.block,turned_val,
    inv_val d h.tiny h.invertible h.block,basis_val d h.tiny h.block,prices_val,
    nodes,tab_val,Pulse.read,equal,test_val,decide_eq_true_eq,eval,Pulse.join]
  rfl

theorem prepare_time (d : Axis V) (p : V → V) (A : Matrix V V K) (D : Finset V)
    (x : Stripe V K) : (prepare d p A D x).time ≤ 620*(d.len+1)^2 := by
  simp only [prepare,bind_time,ref_time,ref_val]
  have a := sheet_time d x
  generalize (sheet d x).val = L
  have b := inv_time d p L
  generalize (inv d p L).val = R
  have c := turned_time d D L R
  generalize (turned d D L R).val = N
  have e := inv_time d p N
  generalize (inv d p N).val = U
  have f := basis_time d p U A
  generalize (basis d p U A).val = B
  have g := prices_time d D x.q
  have h := nodes_time d p N B
  linarith [Nat.zero_le (d.len^2)]

end
end FastLDMI.Ground.Code
