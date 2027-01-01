import FastLDMI.Egret.Heights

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


variable {X W : Type}

def zip : List X → List W → Pulse (List (X × W))
  | [],_ => do let _ ← ref false;ref []
  | i::D,Y => do
    let _ ← ref true
    let i ← ref i
    let _ ← ref D
    Pulse.inspect Y (fun _ => ref []) (fun j Z => do
      let x ← Pulse.join i j
      let L ← zip D Z
      Pulse.cons x L)

theorem zip_val (D : List X) (Y : List W) :
    (zip D Y).val = D.zip Y := by
  induction D generalizing Y with
  | nil => rfl
  | cons i D ih =>
    cases Y with
    | nil => rfl
    | cons j Y =>
      rw [zip]
      simp only [bind_val,ref_val,Pulse.inspect,Pulse.join,Pulse.cons,ih,List.zip_cons_cons]

theorem zip_time (D : List X) (Y : List W) :
    (zip D Y).time ≤ 3+D.length*21 := by
  induction D generalizing Y with
  | nil => exact le_rfl
  | cons i D ih =>
    cases Y with
    | nil => simp [zip,Pulse.inspect];omega
    | cons j Y =>
      rw [zip]
      simp only [bind_time,ref_time,ref_val,Pulse.inspect,Pulse.join,Pulse.cons,List.length_cons]
      have := ih Y;omega

theorem zip_map (f : X → U) (g : X → W) (L : List X) :
    (L.map f).zip (L.map g) = L.map (fun x => (f x,g x)) := by
  induction L <;> simp_all

theorem origin {X W : Type} {D : List X} {Y : List W} {R : X → W → Prop}
    (m : List.Forall₂ R D Y) (f : X → U) {i : U} {y : W}
    (v : (i,y) ∈ (D.map f).zip Y) : ∃ x ∈ D, f x = i ∧ R x y := by
  induction m with
  | nil => simp at v
  | @cons x z D Y a b ih =>
    rw [List.map_cons,List.zip_cons_cons,List.mem_cons] at v
    rcases v with v|v
    · cases v;exact ⟨_,List.mem_cons_self,rfl,a⟩
    obtain ⟨x,t,n⟩ := ih v
    exact ⟨x,List.mem_cons_of_mem _ t,n⟩

theorem present {X W : Type} {D : List X} {Y : List W} {R : X → W → Prop}
    (m : List.Forall₂ R D Y) (f : X → U) {x : X} (v : x ∈ D) :
    ∃ y, (f x,y) ∈ (D.map f).zip Y ∧ R x y := by
  induction m with
  | nil => simp at v
  | @cons z y D Y a b ih =>
    rw [List.map_cons,List.zip_cons_cons]
    rcases List.mem_cons.mp v with rfl|v
    · exact ⟨_,List.mem_cons_self,a⟩
    obtain ⟨x,t,n⟩ := ih v
    exact ⟨x,List.mem_cons_of_mem _ t,n⟩

end
end FastLDMI.Egret
