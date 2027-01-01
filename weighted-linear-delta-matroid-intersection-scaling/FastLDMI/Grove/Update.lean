import FastLDMI.Grove.Reload
import FastLDMI.Grove.Reopen

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Grove.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {v : Axis V} {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

structure Result (V K : Type) where
  store : Store V K
  signal : V → K
  climb : Decision V K
  descend : Decision V K
  remove : Decision V K

def finish (x : Store V K) (g : V → K) (d a b : Decision V K) := do
  let z ← ref x
  let f ← ref g
  let i ← ref d
  let j ← ref a
  let k ← ref b
  ref (Result.mk z f i j k)

theorem finish_val (x : Store V K) (g : V → K) (d a b : Decision V K) :
    (finish x g d a b).val = Result.mk x g d a b := rfl

theorem finish_time (x : Store V K) (g : V → K) (d a b : Decision V K) :
    (finish x g d a b).time = 11 := rfl

def applySignal (v : Axis V) (f : V → K) (d a b : Decision V K) := do
  let x ← resolve v d f
  let y ← resolve v a x
  resolve v b y

theorem applySignal_val (v : Axis V) (f : V → K) (d a b : Decision V K) :
    (applySignal v f d a b).val = ((f ᵥ* d.back) ᵥ* a.back) ᵥ* b.back := by
  simp only [applySignal,bind_val,resolve_val]

theorem applySignal_le (v : Axis V) (f : V → K) (d a b : Decision V K) :
    (applySignal v f d a b).time ≤ 120*(v.len+1) := by
  exact (block (resolve_le ..) fun _ => block (resolve_le ..) fun _ =>
    resolve_le ..).trans (by omega)

def produce (v : Axis V) (C : Finset V) (h : V) (x y : Store V K)
    (f : V → K) (d a b : Decision V K) (w : V → Twig V K) := do
  let M ← fill v C h x y.m d a b
  let z ← assemble y.m y.q M w
  let g ← applySignal v f d a b
  finish z g d a b

def outcome (C : Finset V) (m : V → V) (x : Store V K) (d : Decision V K)
    (u : ℤ) (f : V → K) : Result V K :=
  ⟨clean C m x d u, testRow C m x d u f,d,undo (layer C m x d u),Prune.shear univ (next C m x d u)⟩

theorem hold_m (x : Store V K) (B : Matrix V V K) : (hold x B).m = x.m := rfl

theorem produce_val (z : Scene P C x L) (w : Hunt.Action x.m x.B x.q p f C d)
    (g : Beam C x.q p f) (v : Axis V) (h : V) :
    (produce v C h (hold (layer C P.mate x d 1) x.B) (hold (next C P.mate x d 1) x.B)
      f d (undo (layer C P.mate x d 1)) (Prune.shear univ (next C P.mate x d 1))
      (Prune.record univ (next C P.mate x d 1))).val = outcome C P.mate x d 1 f := by
  unfold produce
  simp only [bind_val,hold_m,fill_val z w g v h,assemble_val,applySignal_val,finish_val]
  rfl

theorem produce_le (v : Axis V) (C : Finset V) (h : V) (x y : Store V K)
    (f : V → K) (d a b : Decision V K) (w : V → Twig V K) :
    (produce v C h x y f d a b w).time ≤ 5300*(v.len+1+Hunt.Code.pairs y.m C) := by
  exact (block (fill_le v C h x y.m d a b) fun _ => block (assemble_time ..).le fun _ =>
    block (applySignal_le ..) fun _ => (finish_time ..).le).trans (by omega)


end
end FastLDMI.Grove.Code
