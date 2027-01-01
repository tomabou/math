import FastLDMI.Heron.Tag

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


def slot (w₀ : Axis U) (S : Slots U) (h i : U) :
    Pulse (Option (Fin w₀.len × Option U)) := do
  let x ← Pulse.read S.hub i
  let m ← equal w₀ x h
  let n ← equal w₀ i h
  let u ← Pulse.read S.height i
  let z ← restrict w₀.len u
  test m (fun _ => test n (fun _ => ref none) (fun _ =>
    Pulse.cases z (fun _ => ref none) (fun b => do
      let v ← Pulse.join b (some i)
      ref (some v)))) (fun _ => ref none)

def buckets (w₀ : Axis U) (S : Slots U) (h : U) := do
  let u ← tab (Quay.fin w₀.len) (fun _ => ref (none : Option U))
  Write.applyAll w₀.indices u (slot w₀ S h)

theorem slot_time (w₀ : Axis U) (S : Slots U) (h i : U) :
    (slot w₀ S h i).time ≤ 40 := by
  simp only [slot,bind_time,restrict_time,Pulse.read,equal,test_time,ref_time]
  cases (restrict w₀.len (S.height i)).val <;>
    simp only [Pulse.cases,Pulse.join,bind_time,ref_time] <;> split_ifs <;> decide

theorem buckets_time (w₀ : Axis U) (S : Slots U) (h : U) :
    (buckets w₀ S h).time ≤ 8+w₀.len*64 := by
  rw [buckets,bind_time]
  have a := tab_le (Quay.fin w₀.len) (p:=fun _ => ref (none : Option U))
    (n:=1) (fun _ => le_rfl)
  rw [fin_len] at a
  have z := Write.cost w₀.indices
    (tab (Quay.fin w₀.len) (fun _ => ref (none : Option U))).val (slot_time w₀ S h)
  change _ ≤ 3+w₀.len*_ at z
  omega

include w

theorem slot_iff {k₀ : Fin w₀.len} {u : Option U} :
    (slot w₀ S h i).val = some (k₀,u) ↔
    S.hub i = h ∧ i ≠ h ∧ S.height i = k₀.val ∧ some i = u := by
  have a : S.height i < w₀.len := by rw [w₀.length_eq];exact height_lt (w:=w) _
  simp only [slot,bind_val,restrict_val,Pulse.read,equal,test_val,ref_val,decide_eq_true_eq,
    dif_pos a,Pulse.cases,Pulse.join]
  split_ifs <;> simp_all [Fin.ext_iff]

theorem bucket_iff (k₀ : Fin w₀.len) :
    (buckets w₀ S h).val k₀ = some i ↔ S.hub i = h ∧ i ≠ h ∧ S.height i = k₀.val := by
  rw [buckets,bind_val]
  constructor
  · intro e
    have s := Write.sound w₀.indices (tab (Quay.fin w₀.len) (fun _ => ref (none : Option U))).val
      (slot w₀ S h) k₀
    rw [e] at s
    rcases s with ⟨d,_⟩|⟨x,_,d⟩
    · contradiction
    obtain ⟨v,m,g,y⟩ := (slot_iff (w:=w)).mp d
    cases y
    exact ⟨v,m,g⟩
  rintro ⟨a,b,c⟩
  refine Write.set _ ⟨i,w₀.contains i,(slot_iff (w:=w)).mpr ⟨a,b,c,rfl⟩⟩ ?_
  intro j _ v z
  obtain ⟨f₀,_,n,y⟩ := (slot_iff (w:=w)).mp z
  rw [← y,Crane.unique (w:=w) (f₀.trans a.symm) (n.trans c.symm)]

end
end FastLDMI.Heron
