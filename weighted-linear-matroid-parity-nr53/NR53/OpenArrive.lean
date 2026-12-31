import NR53.OpenMix
import NR53.EventBound

/-! Discharging the old level of precisely the opened parts.
Every pin exposed this way belongs to a different child part. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical Stages
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {V G : Type} [Fintype V] {C : Family F I V} {S : Hubs C G}
  {g : Guide E}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge

section
variable {U' H' : Type} [Fintype U'] {D' : Family F I U'} {T : Hubs D' H'}
  {a : Stage I} {f : H' → G} {o : G → Prop}

structure Reveals (a : Stage I) (S : Hubs C G) (T : Hubs D' H')
    (f : H' → G) (o : G → Prop) : Prop where
  was : ∀ i, a.pin i = S.hub (S.ofAxis i)
  parent : ∀ i, f (T.ofAxis i) = S.ofAxis i
  keep : ∀ i, ¬o (S.ofAxis i) → T.hub (T.ofAxis i) = S.hub (S.ofAxis i)
  short : ∀ k, o k → a.level (S.hub k) = 1

namespace Reveals
variable (r : Reveals a S T f o)
include r
omit [Fintype U'] [Fintype V] in
theorem below (l : H') : S.ofAxis (T.hub l) = f l := by
  rw [← r.parent,T.own]

def children (r : Reveals a S T f o) : Stage I where
  pin i := T.hub (T.ofAxis i)
  level i := if o (S.ofAxis i) then 0 else a.level i
  fixed i := by rw [T.own]
  common i := by
    have e : a.pin (T.hub (T.ofAxis i)) = a.pin i := by
      rw [r.was,r.was,r.below,r.parent]
    rw [r.below,r.parent,← a.common (T.hub _),e,a.common]
  max i := by split; omega; exact a.max _

omit [Fintype U'] [Fintype V] in
theorem opens (fork : ∀ k, o k → ∃ l m, f l = k ∧ f m = k ∧ l ≠ m) : a.Opens r.children := by
  constructor
  intro k v
  have h : S.hub (S.ofAxis k) = k := (r.was k).symm.trans v
  by_cases m : o (S.ofAxis k)
  · right
    obtain ⟨l,j,u,z,n⟩ := fork _ m
    have w (b : H') (e : f b = S.ofAxis k) : T.hub b ∈ a.part k ∧
        r.children.pin (T.hub b) = T.hub b := by
      simp only [a.member,r.was,r.below,e,h,children,T.own,and_self]
    exact ⟨h ▸ r.short _ m,_,(w l u).1,_,(w j z).1,
      fun y => n (by simpa only [T.own] using congrArg T.ofAxis y),(w l u).2,(w j z).2⟩
  left
  intro i e
  have b : S.ofAxis i = S.ofAxis k := by
    have g := a.member.mp e
    rw [r.was] at g
    simpa only [S.own] using congrArg S.ofAxis g
  have n : ¬o (S.ofAxis i) := b.symm ▸ m
  exact ⟨(r.keep _ n).trans (r.was _).symm,ite_eq_right n⟩

omit [Fintype U'] [Fintype V] in
theorem falls (h : Falling r.children i) : Falling a i ∧ ¬o (S.ofAxis i) := by
  by_cases u : o (S.ofAxis i)
  · simp [Falling,children,u] at h
  · refine ⟨?_,u⟩
    simpa only [Falling,children,ite_eq_right u,r.keep _ u,← r.was] using h

omit [Fintype U'] [Fintype V] in
theorem closed (e : r.children = a) (k : G) : ¬o k := by
  intro m
  have y := congrArg (fun b : Stage I => b.level (S.hub k)) e
  simp [children,S.own,m,r.short k m] at y

end Reveals

end

/-! After simultaneous releases the falling directions remaining
in the potential are attainable on the child problem. -/
section
variable {U' H' : Type} [Fintype U'] {D' : Family F I U'} {T : Hubs D' H'}
  {f : H' → G} {o : G → Prop}
namespace Reveals
variable [Fintype G] (r : Reveals g.stage S T f o)
  (q : Opening T S) (h : EndTime g S B c p u t)
  (valid : q.adj C.c = D'.c)
  (v : ∀ i, ¬o (S.ofAxis i) → ∀ x, q.lift x i = x i)
  (a : Release S g.sign (Opening.pieces q f))

include r q h valid v a

theorem arrives : Arrives r.children T := by
  refine ⟨fun _ => rfl,?_⟩
  intro x
  obtain ⟨y,e,m⟩ := h.simultaneous a x
  obtain ⟨z,d,l⟩ := Opening.subset q r.parent valid e
  refine ⟨z,d,?_⟩
  intro i u
  obtain ⟨j,k⟩ := r.falls u
  rw [← v i k z,l,m i ((g.falling i).mp j)]

variable {E' : T.Resolution} {w : Guide E'} {P : Matrix I I F} {d : I → F}
  {limit : I → ℕ}

theorem progress (next : Scene T P d (g.advance p t) (u-t)) (pref : Prefer w)
    (pos : 0 < t) (event : g.Event B c p u limit t)
    (fork : ∀ k, o k → ∃ l m, f l = k ∧ f m = k ∧ l ≠ m)
    (keep : (∀ k, ¬o k) → Retains g B c P d)
    (endAt : ∀ i, t = limit i → o (S.ofAxis i)) :
    w.stage.fuel (g.advance p t) < g.stage.fuel p := by
  apply event_drop next pref pos event (r.opens fork) (r.arrives q h valid v a)
  intro e
  exact ⟨keep (r.closed e),fun i b => r.closed e _ (endAt i b)⟩

end Reveals
end

end NR53.Skew.Hubs
