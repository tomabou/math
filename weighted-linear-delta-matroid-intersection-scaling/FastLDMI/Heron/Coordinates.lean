import FastLDMI.Heron.Fields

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


def projection (D : Axis (V l)) (T : Fin l.length → U) :=
  tab D fun b => Pulse.view b (fun i => ref i) (Pulse.read T)

theorem projection_val (D : Axis (V l)) : (projection D l.get).val = Crane.proj l := by
  funext b;rcases b with i|i <;>rfl

theorem projection_time (D : Axis (V l)) (T : Fin l.length → U) :
    (projection D T).time ≤ 4+D.len*(6+4) :=
  tab_le D (by rintro (i|i) <;> simp [Pulse.view,Pulse.read])

def mates (D : Axis (V l)) (r : Fin l.length → U) :=
  tab D fun b => Pulse.view b (fun i => ref (inl i : V l))
    (fun y => do let i ← Pulse.read r y; ref (inl i : V l))

theorem mates_val (D : Axis (V l)) (r : Fin l.length → U) :
    (mates D r).val = Crane.mate l r := by
  funext b;rcases b with i|i <;>rfl

theorem mates_time (D : Axis (V l)) (r : Fin l.length → U) :
    (mates D r).time ≤ 4+D.len*(8+4) :=
  tab_le D (by rintro (i|i) <;> simp [Pulse.view,Pulse.read])

def promote (D : Axis (V l)) (f : U → K) :=
  tab D fun b => Pulse.view b (Pulse.read f) (fun _ => ref 0)

theorem promote_val (D : Axis (V l)) (f : U → K) :
    (promote D f).val = Crane.lift l f := by
  funext b;rcases b with i|i <;> simp [promote,tab_val,Pulse.view,Pulse.read]

theorem promote_time (D : Axis (V l)) (f : U → K) :
    (promote D f).time ≤ 4+D.len*(6+4) :=
  tab_le D (by rintro (i|i) <;> simp [Pulse.view,Pulse.read])

def majorArms (H : Finset (V l)) (h : U) (M : List (V l)) := do
  let b ← bit H (inl h)
  test b (fun _ => ref M) (fun _ => ref [])

include w in
theorem majorArms_val (M : List (V l)) :
    (majorArms (star S h l) h M).val = Crane.arms S h l M := by
  simp [majorArms,bit,test_val,star_left,w.heavy,Crane.arms]

theorem majorArms_time (H : Finset (V l)) (h : U) (M : List (V l)) :
    (majorArms H h M).time = 7 := by simp [majorArms,bit,test_time]

end
end FastLDMI.Heron
