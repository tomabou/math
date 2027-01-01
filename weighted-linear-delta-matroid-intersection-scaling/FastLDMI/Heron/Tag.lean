import FastLDMI.Heron.Scatter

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


def initialHub (S : Slots U) (b : V l) : Pulse (V l) :=
  Pulse.view b (fun i => do let j ← Pulse.read S.hub i; ref (inl j)) (fun y => ref (inr y))

def move (l : List U) (T : Fin l.length → U) (y : Fin l.length) :
    Pulse (Option (V l × V l)) := do
  let i ← Pulse.read T y
  let b ← Pulse.join (inl i : V l) (inr y : V l)
  ref (some b)

def headMap (D : Axis (V l)) (S : Slots U) (T : Fin l.length → U) := do
  let a ← tab D (initialHub S)
  Write.applyAll (Quay.fin l.length).indices a (move l T)

theorem head_val (D : Axis (V l)) (o : Roster S h l) :
    (headMap D S l.get).val = Crane.hub S l := by
  rw [headMap,bind_val]
  funext b
  rcases b with i|y
  · rw [hub_left]
    by_cases m : i ∈ l
    · obtain ⟨y,e,g⟩ := tag_ghost (S:=S) m
      rw [g]
      refine Write.set _ ⟨y,Axis.contains _ _,by simp [move,Pulse.read,Pulse.join];exact e⟩ ?_
      intro z _ c v
      simp [move,Pulse.read,Pulse.join] at v
      rw [← v.2]
      exact congrArg inr (o.nodup.get_inj_iff.mp (v.1.trans e.symm))
    rw [tag_low m,Write.unchanged]
    · rfl
    intro z _ c v
    simp [move,Pulse.read,Pulse.join] at v
    exact m (v.1 ▸ List.get_mem l z)
  rw [Write.unchanged]
  · rfl
  intro z _ c
  simp [move,Pulse.read,Pulse.join]

theorem fin_len (n : ℕ) : (Quay.fin n).len = n := by rw [Axis.length_eq,Fintype.card_fin]

theorem head_time (D : Axis (V l)) (S : Slots U) (T : Fin l.length → U) :
    (headMap D S T).time ≤ 8+D.len*12+l.length*29 := by
  rw [headMap,bind_time]
  have a := tab_le D (p:=initialHub S) (n:=8) (by
    rintro (i|i) <;> simp [initialHub,Pulse.view,Pulse.read,ref_time])
  have y := Write.cost (Quay.fin l.length).indices (tab D (initialHub S)).val
    (p:=move l T) (n:=10) (fun _ => le_rfl)
  change _ ≤ 3+(Quay.fin l.length).len * _ at y
  rw [fin_len] at y
  omega

end
end FastLDMI.Heron
