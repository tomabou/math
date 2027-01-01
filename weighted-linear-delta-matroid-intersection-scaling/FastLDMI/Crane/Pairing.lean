import FastLDMI.Crane.Twins
import FastLDMI.Coast.Mirror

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
variable {X : Type} [Fintype X] [DecidableEq X] {a₀ o : X → X} {L : List X} {H : Finset X}

theorem correct (n : L.Nodup) (e : L.length % 2 = 0) (a : X → X) :
    ∃ o, (bundle L a).val = (none,o) ∧ Good L o ∧ ∀ i ∉ L, o i = a i := by
  induction L using List.twoStepInduction with
  | nil => exact ⟨a,rfl,⟨by simp,by simp,by simp⟩,by simp⟩
  | singleton => simp at e
  | cons_cons i j L ih _ =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at n
    simp only [List.length_cons] at e
    obtain ⟨o,r,g,z⟩ := ih n.2.2 (by omega)
    refine ⟨pair i j o,step L i j r,cons g n.1.1 n.1.2 n.2.1,?_⟩
    intro k m
    simp only [List.mem_cons,not_or] at m
    simp [pair,m.1,m.2.1,z _ m.2.2]

def complete (v : Axis X) (L : List X) (a : X → X) := do
  let b ← tab v (read a)
  let b ← bundle L b
  Pulse.snd b

theorem charge (v : Axis X) (L : List X) (a : X → X) :
    (complete v L a).time ≤ 11 + v.len*7 + L.length*31 := by
  simp only [complete,bind_time,Pulse.snd]
  have ta := tab_le v (p:=read a) (n:=3) (fun _ => le_rfl)
  have tb := cost L (tab v (read a)).val
  omega

theorem mirror (v : Axis X) (e : L.length % 2 = 0) (n : L.Nodup) (m : ∀ i, i ∈ L ↔ i ∈ H)
    (f : ∀ i, a₀ (a₀ i) = a₀ i) (q : Whole a₀ H)
    (s : ∀ i ∉ H, ∃! j, a₀ j = a₀ i ∧ a₀ j ≠ j) :
    Coast.Mirror a₀ (complete v L a₀).val Hᶜ := by
  obtain ⟨o,p,g,z⟩ := correct n e a₀
  have b : (complete v L a₀).val = o := by
    simp only [complete,bind_val,show (tab v (read a₀)).val = a₀ from rfl,p]
    rfl
  rw [b]
  have other (i : X) (r : i ∉ L) (j : X) : a₀ j = a₀ i → j ∉ L := by
    intro y k
    exact r ((m i).mpr (q _ ((m j).mp k) _ y.symm))
  have off (i : X) (r : i ∉ L) : a₀ i ∉ L := other i r _ (f i)
  have split (i : X) (r : i ∉ L) (j : X) : a₀ j = a₀ i ↔ o j = o i := by
    rw [z _ r]
    by_cases u : j ∈ L
    · exact iff_of_false (fun e => other i r _ e u) (fun e => off i r (e ▸ g.closed _ u))
    rw [z _ u]
  refine ⟨⟨?_,?_⟩,fun i y => (z _ (mt (m i).mp (mem_compl.mp y))).symm,
    fun i y => split _ (mt (m i).mp (mem_compl.mp y))⟩
  · intro i
    by_cases u : i ∈ L
    · exact g.fix i u
    rw [z _ u,z _ (off _ u),f]
  intro i
  by_cases u : i ∈ L
  · obtain ⟨j,⟨k,d,v⟩,r⟩ := g.arm _ u
    refine ⟨j,⟨d,v⟩,?_⟩
    rintro x ⟨t,h⟩
    by_cases a : x ∈ L
    · exact r x ⟨a,t,h⟩
    exact (off x a ((t.symm.trans (z _ a)) ▸ g.closed _ u)).elim
  obtain ⟨j,⟨k,d⟩,r⟩ := s _ (mt (m i).mpr u)
  refine ⟨j,⟨(split i u j).mp k,by rw [z _ (other i u j k)];exact d⟩,?_⟩
  rintro x ⟨t,h⟩
  have a := (split i u x).mpr t
  rw [z _ (other i u x a)] at h
  exact r x ⟨a,h⟩
end Twins

end
end FastLDMI.Crane
