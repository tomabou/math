import FastLDMI.Heron.Lists

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Heron
open Global.Finder Arms Polar Star Crane Pulse
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}
variable {M : List (V l)} {c : Crown S h l M} {b : V l}
attribute [local instance 2000] instBEqOfDecidableEq
variable {R : List (V l)} {D : Axis (V l)} {w₀ : Axis U} {n : ℕ}


def same (n m : ℕ) := do
  let a ← Pulse.le n m
  let b ← Pulse.le m n
  both a b

theorem same_iff (n m : ℕ) : (same n m).val ↔ n = m := by
  simp only [same,bind_val,both_val,Pulse.le,decide_eq_true_eq]
  omega

theorem same_time (n m : ℕ) : (same n m).time = 11 := by
  simp [same,bind_time,Pulse.le,Pulse.both,test_time]

def predTest (w₀ : Axis U) (S : Slots U) (i j : U) := do
  let x ← Pulse.read S.hub i
  let y ← Pulse.read S.hub j
  let c ← equal w₀ x y
  let z ← Pulse.read S.height i
  let a ← Pulse.read S.height j
  let a ← plus a 1
  let e ← same z a
  both c e

theorem pred_iff : (predTest w₀ S i j).val ↔
    S.hub i = S.hub j ∧ S.height i = S.height j + 1 := by
  simp only [predTest,bind_val,both_val,Pulse.read,Pulse.equal,plus,decide_eq_true_eq,same_iff]

theorem pred_time (w₀ : Axis U) (S : Slots U) (i j : U) :
    (predTest w₀ S i j).time ≤ 40 := by
  simp [predTest,bind_time,Pulse.read,Pulse.equal,plus,same_time,Pulse.both,test_time]

def prior (w₀ : Axis U) (S : Slots U) (l : List U) (T : Fin l.length → U) :=
  tab (Quay.fin l.length) fun y => do
    let i ← Pulse.read T y
    first w₀.indices (predTest w₀ S i) i

include w in
theorem prior_ok (o : Roster S h l) (w₀ : Axis U) :
    Plan S h l (prior w₀ S l l.get).val := by
  refine ⟨o,fun y => pred_iff (w₀:=w₀) |>.mp ?_⟩
  obtain ⟨j,m⟩ := predecessor (w:=w) ((o.mem _).mp (List.get_mem l y))
  exact first_ok (x:=l.get y) (L:=w₀.indices) ⟨j,w₀.contains _,pred_iff.mpr m⟩

theorem prior_time (w₀ : Axis U) (S : Slots U) (l : List U) (T : Fin l.length → U) :
    (prior w₀ S l T).time ≤ 4+l.length*(11+w₀.len*58) := by
  have a : (Quay.fin l.length).len = l.length := by rw [Axis.length_eq,Fintype.card_fin]
  unfold prior
  convert tab_le (Quay.fin l.length) (n:=7+w₀.len*58)
    (p:=fun y => do
      let i ← Pulse.read T y
      first w₀.indices (predTest w₀ S i) i) (fun y => by
        simp only [bind_time,Pulse.read]
        have t := first_time w₀.indices (T y) (pred_time w₀ S (T y))
        change _ ≤ 3 + w₀.len*(40+18) at t
        omega) using 1
  rw [a]
  ring

end
end FastLDMI.Heron
