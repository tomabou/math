import FastLDMI.Arms.TJ.Single

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Crowd

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


def Span (h : V → V) (B : Matrix V V K) (s : Finset V)
    (l : List V) (C : V → V → K) :=
  ∀ r, (∀ j ∈ l, ¬hit h B s (C j) r) → blank s r

def SiteOf (s : Finset V) (C : V → V → K) (j : V) : Site V K := ⟨s,j,C j⟩

theorem awake (z : Span h B s l C)
    (q : March h B s P (X.zone ∪ t))
    (c : Cross B X.zone t X.normal (B X.pivot))
    (x : X.Active h B) (a : Clean h B s) :
    (∃ j ∈ l, ¬X.off (C j)) ∨ ∃ H ∈ P, ¬ X.off (B H.pivot) := by
  by_contra! bad
  obtain ⟨b,m⟩ := bad
  let e := piece X.zone X.normal
  have v : X.off e := fun i n => by simp [e,piece,n,x.mem,x.one]
  have u := z e (fun j n => q.shadow c x a m (b j n) v (fun _ _ k => if_neg k))
  have g := u _ (q.sub (mem_union_left _ x.mem))
  simp [e,piece,x.mem,x.one] at g

theorem incoming (z : Span h B s l C) (q : March h B s P t)
    (a : Clean h B s)
    (m : ∀ j ∈ l, ((start (C j) f).process h B P).F r = 0) :
    (∀ j ∈ l, C j ⬝ᵥ r = 0) ∧ ∀ H ∈ P, B H.pivot ⬝ᵥ r = 0 := by
  induction P using List.reverseRecOn generalizing t r with
  | nil => exact ⟨m,by simp⟩
  | append_singleton L X ih =>
    obtain ⟨_,p,w⟩ := q.split
    obtain ⟨_,u,rfl,c,g⟩ := w.step
    obtain rfl := g.last
    have y := a.restrict (subset_union_left.trans p.sub) u.whole
    have h₀ j k := (advance_F_zero (p := (start (C j) f).process h B L)
      (h:=h) (B:=B) (X:=X) (x:=r)).mp (by have b := m j k;rw [process_snoc] at b;exact b)
    obtain ⟨n,b⟩ := ih p (fun j k => (h₀ j k).1)
    refine ⟨n,?_⟩
    intro H q
    rcases List.mem_append.mp q with z|z
    · exact b _ z
    rw [List.mem_singleton.mp z]
    by_contra w
    have blocked t (e : Packet h X.zone t) :=
      ih p (fun j k => ((h₀ j k).2 t e).resolve_right w)
    rcases awake ‹Span h B s l C› p c u a with ⟨j,m,n⟩|⟨Y,m,n⟩
    · obtain ⟨t,e,h⟩ := (u.power _ n).response y
      exact h ((blocked t e).1 _ m)
    obtain ⟨t,e,h⟩ := (u.power _ n).response y
    exact h ((blocked t e).2 _ m)

end Crowd

end
end FastLDMI.Arms.TJ
