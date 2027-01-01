import FastLDMI.Egret.Zip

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


def storePull (s : U × Stub U V) := do
  let i ← Pulse.fst s
  let a ← Pulse.snd s
  let y ← Pulse.snd a
  let b ← Pulse.join i (some y)
  ref (some b)

def basket (w₀ : Axis U) (D : List U) (Y : List (Stub U V)) := do
  let x ← tab w₀ (fun _ => ref (none : Option (Pull V)))
  let T ← zip D Y
  Heron.Write.applyAll T x storePull

theorem basket_time (w₀ : Axis U) (D : List U) (Y : List (Stub U V)) :
    (basket w₀ D Y).time ≤ 12+w₀.len*5+D.length*55 := by
  have a := tab_le w₀ (p:=fun _ => ref (none : Option (Pull V))) (n:=1) (fun _ => le_rfl)
  have z := zip_time D Y
  have e := Heron.Write.cost (D.zip Y) (tab w₀ (fun _ => ref (none : Option (Pull V)))).val
    (p:=storePull) (n:=15) (fun _ => le_rfl)
  rw [List.length_zip] at e
  simp only [basket,bind_time,zip_val];omega

include b o
theorem get (w₀ : Axis U) (m : e ∈ Z) :
    ∃ y, (basket w₀ (Z.map tag) Y).val (tag e) = some y ∧
      (y ()).Ensures (· = e.pick) n := by
  obtain ⟨s,d,v⟩ := present o tag m
  simp only [basket,bind_val,zip_val]
  have a := Heron.Write.sound ((Z.map tag).zip Y)
    (tab w₀ (fun _ => ref (none : Option (Pull V)))).val storePull (tag e)
  rcases a with ⟨_,h⟩|⟨⟨i,t⟩,p,g⟩
  · exact (h _ d (some s.2) rfl).elim
  simp only [storePull,bind_val,Pulse.fst,Pulse.snd,Pulse.join,ref_val,
    Option.some.injEq,Prod.mk.injEq] at g
  obtain ⟨rfl,g⟩ := g
  obtain ⟨x,j,r,k⟩ := origin o tag p
  rw [Labels.inject (b:=b) j m r] at k
  exact ⟨_,g.symm,k.2⟩

end
end FastLDMI.Egret
