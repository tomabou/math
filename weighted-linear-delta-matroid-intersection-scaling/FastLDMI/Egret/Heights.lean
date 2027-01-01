import FastLDMI.Egret.Number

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


def stamp (i : U) (r : ℕ × (U → ℕ)) := do
  let n ← Pulse.fst r
  let y ← Pulse.snd r
  let h ← plus n 1
  let y ← put y i h
  Pulse.join h y

def number (D : List U) (x : U → ℕ) := roll D ref (0,x) stamp

theorem number_time (D : List U) (x : U → ℕ) :
    (number D x).time ≤ 3+D.length*(1+19+6) :=
  roll_le (n:=1) (m:=19) _ _ _ (fun _ => le_rfl) (fun _ _ => le_rfl)

theorem number_val (D : List U) :
    (number D 0).val = (D.length,height D) := by
  induction D with
  | nil => rfl
  | cons i D ih =>
    unfold number at *
    rw [roll]
    simp only [ih,ref_val,stamp,bind_val,Pulse.fst,Pulse.snd,plus,Pulse.put,Pulse.join,
      List.length_cons,Prod.mk.injEq,true_and]
    funext j
    by_cases e : j = i
    · subst j;simp [height]
    rw [Function.update_of_ne e]
    simp [height,List.idxOf_cons,e,Ne.symm e,beq_eq_false_iff_ne.mpr (Ne.symm e)]

def ranks (w₀ : Axis U) (D : List U) := do
  let x ← tab w₀ fun _ => ref 0
  let v ← number D x
  Pulse.snd v

theorem ranks_val (w₀ : Axis U) (D : List U) : (ranks w₀ D).val = height D := by
  have v : (tab w₀ (fun _ => ref 0)).val = (0 : U → ℕ) := rfl
  rw [ranks,bind_val,bind_val,v,number_val];rfl

theorem ranks_time (w₀ : Axis U) (D : List U) :
    (ranks w₀ D).time ≤ 11+w₀.len*5 + D.length*26 := by
  have a := tab_le w₀ (p:=fun _ => ref (0:ℕ)) (n:=1) (fun _ => le_rfl)
  have b := number_time D (tab w₀ (fun _ => ref 0)).val
  simp only [ranks,bind_time,Pulse.snd];omega

end
end FastLDMI.Egret
