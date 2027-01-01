import FastLDMI.Crane.Small
import FastLDMI.Pulse.Scalar

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Crane
open Global.Finder Arms Polar Star
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}
variable {M : List (V l)} {c : Crown S h l M} {b : V l}
attribute [local instance 2000] instBEqOfDecidableEq


namespace Twins
open Pulse
variable {X : Type} [DecidableEq X] {a₀ o : X → X} {L : List X} {i₀ j₀ : X}

def pair (i j : X) (a : X → X) := Function.update (Function.update a i i) j i

def push (i : X) (p : Option X × (X → X)) := do
  let v ← Pulse.fst p
  let a ← Pulse.snd p
  Pulse.cases v (fun _ => Pulse.join (some i) a) (fun j => do
    let b ← put a i i
    let c ← put b j i
    Pulse.join none c)

def bundle (L : List X) (a : X → X) := roll L ref ((none : Option X),a) push

theorem step (L : List X) (i j : X) (e : (bundle L a₀).val = (none,o)) :
    (bundle (i::j::L) a₀).val = (none,pair i j o) := by
  unfold bundle at *
  rw [roll,roll]
  simp only [e]
  rfl

theorem cost (L : List X) (a : X → X) :
    (bundle L a).time ≤ 3 + L.length*(1+24+6) := by
  refine roll_le L (p:=ref) (none,a) push (n:=1) (m:=24) (fun _ => le_rfl) ?_
  rintro i ⟨_|j,p⟩ <;> simp [push,Pulse.fst,Pulse.snd,Pulse.cases,Pulse.put,Pulse.join,Pulse.link] <;> try exact le_rfl

structure Good (L : List X) (a : X → X) : Prop where
  closed : ∀ i ∈ L, a i ∈ L
  fix : ∀ i ∈ L, a (a i) = a i
  arm : ∀ i ∈ L, ∃! j, j ∈ L ∧ a j = a i ∧ a j ≠ j

@[simp] theorem left (a : X → X) (i j : X) : pair i j a i = i := by
  by_cases v : i = j
  · subst j; simp [pair]
  simp [pair,v]
@[simp] theorem right (a : X → X) (i j : X) : pair i j a j = i := by simp [pair]

theorem on_tail (v : i₀ ∉ L) (w : j₀ ∉ L) (x : X) (m : x ∈ L) :
    pair i₀ j₀ o x = o x := by
  have a : x ≠ i₀ := fun e => v (e ▸ m)
  have b : x ≠ j₀ := fun e => w (e ▸ m)
  simp [pair,a,b]

theorem cons (g : Good L o) (n : i₀ ≠ j₀) (v : i₀ ∉ L) (u : j₀ ∉ L) :
    Good (i₀::j₀::L) (pair i₀ j₀ o) := by
  have eq := on_tail (o:=o) v u
  have fresh (b : X) (m : b ∈ L) : o b ≠ i₀ := fun e => v (e ▸ g.closed b m)
  have front : ∃! j, j ∈ i₀::j₀::L ∧ pair i₀ j₀ o j = i₀ ∧ pair i₀ j₀ o j ≠ j := by
    refine ⟨j₀,by simp [n],?_⟩
    rintro b ⟨m,e,s⟩
    simp only [List.mem_cons] at m
    rcases m with rfl|rfl|m
    · exact (s e).elim
    · rfl
    rw [eq b m] at e
    exact (fresh b m e).elim
  constructor
  · intro x m
    simp only [List.mem_cons] at m
    rcases m with rfl|rfl|m
    · simp
    · simp
    rw [eq x m];simp [g.closed _ m]
  · intro x m
    simp only [List.mem_cons] at m
    rcases m with rfl|rfl|m
    · simp
    · simp
    rw [eq x m,eq _ (g.closed _ m),g.fix _ m]
  intro x m
  simp only [List.mem_cons] at m
  rcases m with rfl|rfl|m
  · rw [left];exact front
  · rw [right];exact front
  obtain ⟨b,⟨k,p,r⟩,d⟩ := g.arm x m
  rw [eq x m]
  refine ⟨b,⟨by simp [k],by rw [eq _ k,p],by rw [eq _ k];exact r⟩,?_⟩
  rintro z ⟨t,y,a⟩
  simp only [List.mem_cons] at t
  rcases t with rfl|rfl|t
  · rw [left] at y; exact (fresh x m y.symm).elim
  · rw [right] at y; exact (fresh x m y.symm).elim
  rw [eq z t] at y a
  exact d _ ⟨t,y,a⟩

end Twins

end
end FastLDMI.Crane
