import FastLDMI.Heron.Budget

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


def prevails (w₀ : Axis U) (S : Slots U) (u : Finset (V l)) (i j : U) := do
  let m ← bit u (inl j)
  let a ← Pulse.read S.hub i
  let b ← Pulse.read S.hub j
  let c ← equal w₀ b a
  let s ← Pulse.read S.height i
  let t ← Pulse.read S.height j
  let e ← lt s t
  let y ← Pulse.both c e
  Pulse.both m y

theorem prevails_iff : (prevails w₀ S u i j).val ↔
    inl j ∈ u ∧ S.hub j = S.hub i ∧ S.height i < S.height j := by
  simp only [prevails,bind_val,bit,Pulse.read,equal,lt,both_val,decide_eq_true_eq]

def retain (w₀ : Axis U) (S : Slots U) (l : List U) (u : Finset (V l)) (i : U) := do
  let m ← bit u (inl i)
  let b ← Pulse.read S.hub i
  let y ← equal w₀ b i
  let z ← Pulse.neg y
  let j ← Crag.any l (prevails w₀ S u i)
  let j ← Pulse.neg j
  let c ← Pulse.both z j
  Pulse.both m c

def extract (w₀ : Axis U) (S : Slots U) (l : List U) (u : Finset (V l)) :=
  mask w₀ (retain w₀ S l u)

theorem extract_time (w₀ : Axis U) (S : Slots U) (l : List U) (u : Finset (V l)) :
    (extract w₀ S l u).time ≤ 4+w₀.len*(40+l.length*45+4) := by
  refine mask_le w₀ (fun i => ?_)
  have z (j : U) : (prevails w₀ S u i j).time ≤ 36 := by
    simp [prevails,Pulse.both,bit,equal,lt,test_time,Pulse.read]
  have y := Crag.any_le (l:=l) z
  simp only [retain,bind_time,Pulse.neg,Pulse.both,test_time,ref_time,ite_self,bit,equal,Pulse.read]
  omega

include w
theorem extract_val (o : Roster S h l) (w₀ : Axis U) (u : Finset (V l)) :
    (extract w₀ S l u).val = Crane.decode S h l u := by
  ext i
  simp only [extract,mask_val,Axis.mem_bits,retain,bind_val,bit,equal,Pulse.read,both_val,
    neg_val,decide_eq_true_eq,Crag.any_iff,prevails_iff,Crane.decode,Track.mem_top,pull_mem]
  constructor
  · rintro ⟨v,b,n⟩
    refine ⟨⟨v,b⟩,fun j g r => ?_⟩
    change S.hub j = S.hub i at r
    by_cases z : S.hub i = h
    · rw [flat z,flat (r.trans z)]
    have u₀ : S.hub j ≠ h := fun m => z (r.symm.trans m)
    rw [ascent u₀,ascent z]
    have p := positive (w:=w) b
    by_contra! a₀
    exact n ⟨j,(o.mem _).mpr ⟨u₀,by omega⟩,g.1,r,by omega⟩
  rintro ⟨⟨v,b⟩,n⟩
  refine ⟨v,b,?_⟩
  rintro ⟨j,m,x,r,y⟩
  obtain ⟨a',z⟩ := (o.mem _).mp m
  have pj : S.hub j ≠ j := fun e => by have := (tall (w:=w) _).mpr e;omega
  have p := n j ⟨x,pj⟩ r
  rw [ascent a',ascent (show S.hub i ≠ h from fun e => a' (r.trans e))] at p
  omega

end
end FastLDMI.Heron
