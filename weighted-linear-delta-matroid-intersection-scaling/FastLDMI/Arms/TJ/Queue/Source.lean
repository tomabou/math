import FastLDMI.Arms.TJ.Lane.Two

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Queue

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

variable {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : I → I → K} {S : Finset (Lane.Idx A I)} {a₀ b₀ : A}
    {p₀ : Lane.Idx A I × Lane.Idx A I}
open Lane Crowd Group

structure Source (l : List V) (π : A → V) : Prop where
  listed : ∀ a, π a ∈ l
  cover : ∀ i ∈ l, ∃ a, π a = i
  earlier : ∀ a b, l.idxOf (π b) ≤ l.idxOf (π a) → b ≤ a → π b = π a
  distinct : Function.Injective π

abbrev Start (l : List V) := (Fin l.length)ᵒᵈ

def designation (l : List V) (a : Start l) := l.get (OrderDual.ofDual a)

theorem Source.designate (q : l.Nodup) : Source l (designation l) := by
  refine ⟨fun _ => List.get_mem ..,fun i u => ?_,?_,?_⟩
  · obtain ⟨n,rfl⟩ := List.get_of_mem u
    exact ⟨OrderDual.toDual n,rfl⟩
  · intro a b h v
    rw [designation,designation,List.get_idxOf q,List.get_idxOf q] at h
    exact congrArg l.get (le_antisymm (show OrderDual.ofDual b ≤ OrderDual.ofDual a from h) v)
  intro a b e
  exact OrderDual.ofDual.injective (q.get_inj_iff.mp e)

def feed (π : A → V) (J : V → Board I K) (H : I → I → K) :=
  sheet (fun a => J (π a)) H

def env (π : A → V) (J : V → Board I K) (H : I → I → K) (v : I → V → K) (r : V → K) :=
  columns (fun a => J (π a)) H (TF.row v r)

def Fits (l : List V) (J : V → Board I K) (H : I → I → K) :=
  ∀ j ∈ l, (J j).2 = H

theorem Source.fit (u : Source l π) (v : Fits l J H) :
    Lane.Fit (fun a => J (π a)) H := fun a => v _ (u.listed a)

theorem Source.refute (u : Source l π) (w : Fits l J H)
    (e : Refuted (symbols (feed π J H)) (wide A (TF.row v r)) univ (pos X.cap,pos i)) :
    ∀ j ∈ l, ∀ b, ¬Pass (J j) v r X i b := by
  intro j m t y
  obtain ⟨a,rfl⟩ := u.cover j m
  exact e (bundle a t) (subset_univ _) ((agree (u.fit w)).mpr y)

end Queue

end
end FastLDMI.Arms.TJ
