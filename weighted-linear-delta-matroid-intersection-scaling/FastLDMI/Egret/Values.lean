import FastLDMI.Egret.Paint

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
variable {align : (special L.entries).map tag = A}


def output (A : List U) (y : List K) (k : U) (d : K) := do
  let a ← zip A y
  let z ← Heron.Write.applyAll a (0 : U → K) fun x => ref (some x)
  Pulse.put z k d

theorem output_time (A : List U) (y : List K) (k : U) (d : K) :
    (output A y k d).time ≤ 12+A.length*41 := by
  have y₀ := zip_time A y
  have n := Heron.Write.cost (A.zip y) (0 : U → K) (p:=fun x => ref (some x))
    (n:=1) (fun _ => le_rfl)
  rw [List.length_zip] at n
  simp only [output,bind_time,Pulse.put,zip_val];omega

/-- One write for each public label and one for the blank. The zero
extension of an output outside these addresses is never queried. -/
def evaluate (send : Send U K) (k p : U) (f : U → K) (A : List U) (x : U → K) := do
  let e ← Pulse.read x p
  let a ← Pulse.read f p
  let b ← finv a
  let d ← fmul e b
  let r ← send x
  let Y ← Pulse.fst r
  let S ← Pulse.snd r
  let y ← output A Y k d
  Pulse.join y S

include τ align in
theorem outputs (x : U → K) (d : K) :
    let z := (output A ((special L.entries).map (act x)) k d).val
    z k = d ∧ ∀ e ∈ special L.entries, z (tag e) = act x e := by
  simp only [output,bind_val,zip_val,←align,zip_map,Pulse.put,Function.update_self,true_and]
  intro e m
  rw [Function.update_of_ne (Labels.available (b:=τ) (List.mem_of_mem_filter m))]
  refine Heron.Write.set _ ⟨_,List.mem_map_of_mem m,rfl⟩ ?_
  rintro ⟨i,y⟩ b v w
  obtain ⟨z,t,r⟩ := List.mem_map.mp b
  cases r
  simp only [ref_val,Option.some.injEq,Prod.mk.injEq] at w
  rw [← w.2,Labels.inject (b:=τ) (List.mem_of_mem_filter t) (List.mem_of_mem_filter m) w.1]

include fast
theorem evaluate_time (k p : U) (f : U → K) (A : List U) (x : U → K) :
    (evaluate send k p f A x).time ≤ 44+n+A.length*41 := by
  have u := (fast x).2
  have y := output_time A (send x).val.1 k (x p*(finv (f p)).val)
  have v := finv_le (f p)
  simp only [evaluate,bind_time,Pulse.read,fmul,Pulse.fst,Pulse.snd,Pulse.join]
  omega

include τ align in
theorem evaluate_ok (k₀ : U) (f : U → K) (x : U → K) :
    (evaluate send k k₀ f A x).Ensures (Values k k₀ f L tag x)
      (44+n+A.length*41) := by
  obtain ⟨a,b⟩ := (fast x).1
  refine ⟨?_,evaluate_time (fast:=fast) _ _ _ _ _⟩
  simp only [evaluate,bind_val,Pulse.read,fmul,Pulse.fst,Pulse.snd,Pulse.join,a,finv_val,← div_eq_mul_inv]
  have v := outputs (τ:=τ) (align:=align) x (x k₀/f k₀)
  exact ⟨v.1,v.2,b⟩

end
end FastLDMI.Egret
