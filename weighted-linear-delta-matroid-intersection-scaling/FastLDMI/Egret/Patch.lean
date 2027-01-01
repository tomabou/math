import FastLDMI.Egret.Send

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Egret
open Global.Finder Arms Polar Reef Crag Ibis
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}
variable {g₀ : Rules S B f q h k p L pick} [DecidableEq K]
variable {J A : List U} {tag : Ink U V K → U}
variable {b : Labels k Z J tag} {τ : Labels k L.entries J tag}
    {ρ : U → ℤ} {m : Heavy.Machine U K} {γ n c N : ℕ} {w₀ : Axis U}
    {T : Folio U V K} {Y : List (Stub U V)}
variable {D : List U} {v : Pool k Z A} {o : List.Forall₂ (Match n) Z Y}
open Pulse
variable {C : Context U V K} {send : Send U K} {fast : Fast L send n}
    {J₀ : List U} {X : Site V K} {c₀ d₀ b₀ n₀ : ℕ} {j₀ : Carries C X L T c₀ d₀ b₀ n₀}


def swatch (a : ℤ) (p : U × K) := do
  let i ← Pulse.fst p
  let z ← Pulse.snd p
  let y ← fzero z
  test y (fun _ => ref none) (fun _ => do
    let v ← Pulse.join i a
    ref (some v))

theorem swatch_iff {j : U} {a t : ℤ} {v : K} :
    (swatch a (i,v)).val = some (j,t) ↔ v ≠ 0 ∧ i = j ∧ a = t := by
  simp [swatch,Pulse.fst,Pulse.snd,test_val,fzero,Pulse.join]

def patch (w₀ : Axis U) (send : Send U K) (q : U → ℤ) (A : List U) (ρ : U → ℤ) (i : U) :=
  do
    let v ← probe w₀ send i
    let y ← zip A v
    let t ← Pulse.read q i
    Heron.Write.applyAll y ρ (swatch t)

include fast
theorem patch_time (w₀ : Axis U) (q : U → ℤ) (A : List U) (ρ : U → ℤ) (i : U) :
    (patch w₀ send q A ρ i).time ≤ 20+w₀.len*11+n+A.length*57 := by
  have t := (probe_ok (fast:=fast) w₀ i).2
  have z := zip_time A (probe w₀ send i).val
  have b := Heron.Write.cost (A.zip (probe w₀ send i).val) ρ
    (p:=swatch (q i)) (n:=17) (by
      intro p
      simp only [swatch,bind_time,Pulse.fst,Pulse.snd,fzero,test_time,ref_time,Pulse.join]
      split <;> decide)
  simp only [patch,bind_time,Pulse.read,zip_val]
  rw [List.length_zip] at b
  omega

theorem patch_rule (u : (special L.entries).map tag = A) {j : U} {v : ℤ} :
    (patch w₀ send q A ρ i).val j = v → (ρ j = v ∧
      (∀ e ∈ special L.entries, e.vec i ≠ 0 → tag e ≠ j)) ∨
      ∃ e ∈ special L.entries, e.vec i ≠ 0 ∧ tag e = j ∧ q i = v := by
  simp only [patch,bind_val,(probe_ok (fast:=fast) w₀ i).1,zip_val,← u,zip_map,Pulse.read]
  rintro rfl
  let y := fun e : Ink U V K => (tag e,e.vec i)
  rcases Heron.Write.sound ((special L.entries).map y) ρ (swatch (q i)) j with
    ⟨b,m⟩|⟨⟨k,x⟩,n,h⟩
  · refine .inl ⟨b.symm,?_⟩
    intro e a b r
    exact m _ (List.mem_map_of_mem a) (q i) (swatch_iff.mpr ⟨b,r,rfl⟩)
  obtain ⟨e,v,r⟩ := List.mem_map.mp n
  cases r
  exact .inr ⟨e,v,swatch_iff.mp h⟩

end
end FastLDMI.Egret
