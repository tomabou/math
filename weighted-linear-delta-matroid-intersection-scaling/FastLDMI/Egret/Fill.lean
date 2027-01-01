import FastLDMI.Egret.Mark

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


def label (k : U) (s : Stub U V) (A : List U) := do
  let x ← Pulse.fst s
  Pulse.cases x (fun _ =>
    Pulse.inspect A (fun _ => Pulse.join k []) (fun i D => Pulse.join i D))
    (fun i => Pulse.join i A)

def assign (k : U) : List (Stub U V) → List U → Pulse (List U)
  | [],_ => do let _ ← ref false;ref []
  | s::Y,A => do
    let _ ← ref true
    let b ← ref s
    let _ ← ref Y
    let a ← label k b A
    let i ← Pulse.fst a
    let D ← Pulse.snd a
    let y ← assign k Y D
    Pulse.cons i y

theorem label_le (k : U) (s : Stub U V) (A : List U) : (label k s A).time ≤ 14 := by
  rcases s with ⟨_|i,r⟩ <;> cases A <;> simp [label,Pulse.fst,Pulse.cases,Pulse.inspect,Pulse.join]

theorem assign_le (k : U) (Y : List (Stub U V)) (A : List U) :
    (assign k Y A).time ≤ 3+Y.length*33 := by
  induction Y generalizing A with
  | nil => exact le_rfl
  | cons s Y ih =>
    have z := label_le k s A
    have e := ih (label k s A).val.2
    rw [assign]
    simp only [bind_time,ref_val,ref_time,Pulse.fst,Pulse.snd,Pulse.cons,List.length_cons]
    omega

theorem assign_some {s : Stub U V} (r : s.1 = some i) :
    (assign k (s::Y) A).val = i::(assign k Y A).val := by
  rw [assign]
  simp only [label,bind_val,ref_val,Pulse.fst,Pulse.snd,Pulse.cons,r]
  rfl

theorem assign_none {s : Stub U V} (r : s.1 = none) :
    (assign k (s::Y) (i::A)).val = i::(assign k Y A).val := by
  rw [assign]
  simp only [label,bind_val,ref_val,Pulse.fst,Pulse.snd,Pulse.cons,r]
  rfl

structure Fits (Z : List (Ink U V K)) (A D : List U) (tag : Ink U V K → U) : Prop where
  keep : ∀ e ∈ Z, ∀ i, e.name = some i → tag e = i
  spare : (special Z).map tag = A
  rows : Z.map tag = D

theorem Fits.extend (g : Fits Z A D tag) (n : e ∉ Z) (i : U)
    (h : ∀ j, e.name = some j → i = j) :
    ∃ tag', Fits (e::Z) (if e.name.isNone then i::A else A) (i::D) tag' := by
  classical
  let tag' (x : Ink U V K) := if x = e then i else tag x
  have v (x : Ink U V K) (b : x ∈ Z) : tag' x = tag x :=
    if_neg (fun r : x = e => n (r ▸ b))
  have t : tag' e = i := if_pos rfl
  have s : (special Z).map tag' = A :=
    (List.map_congr_left (fun _ m => v _ (List.mem_of_mem_filter m))).trans g.spare
  refine ⟨tag',?_,?_,?_⟩
  · intro z m j k
    rcases List.mem_cons.mp m with rfl|a
    · rw [t];exact h _ k
    rw [v _ a];exact g.keep _ a _ k
  · unfold Crag.special at s ⊢
    rw [List.filter_cons];split <;> simp only [List.map_cons,s,t]
  rw [List.map_cons,t,List.map_congr_left v,g.rows]

end
end FastLDMI.Egret
