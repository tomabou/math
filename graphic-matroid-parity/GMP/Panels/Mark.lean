import GMP.Panels.Lift
import GMP.Panels.Accurate

/-!
# Reading the impact of an actual pivot

An actual pivot has a pending virtual representative. A single
known color among the pending siblings gets the impact. If two
distinct colors occur, the common outgoing row cannot meet any
single-color certificate.
-/

namespace GMP.Panels.Board

open UMP.Root Finset

variable {R X : Type} {V : Board X} {B : Board R} {name : X → R}
  {u : Front X} {S : Finset X} {E F : Option X} {a b x y : X} {i j : R}
  {g : Copies V B name}

inductive Mark (u : Front X) (S : Finset X) : Option X → Prop where
  | single (D : X) (same : ∀ a ∈ S, u.keep a = true → u.tint a = D) : Mark u S (some D)
  | several (a b : X) (left : a ∈ S) (right : b ∈ S) (ka : u.keep a = true)
      (kb : u.keep b = true) (different : u.tint a ≠ u.tint b) : Mark u S none

theorem Mark.unique (h : Mark u S E) (e : E = some x) (a : X) (ha : a ∈ S)
    (active : u.keep a = true) : u.tint a = x := by
  subst E
  cases h with
  | single _ eq => exact eq _ ha active

namespace Copies

/-- The low copies start in a common color. Their numerical input
need not be consulted to keep them in that color. -/
def Grouped (g : Copies V B name) (u : Front X) : Prop :=
  ∀ i, (B.FixedIn name i (g.siblings i) (g.weights i) ∧
    ∀ a ∈ g.siblings i, ∀ b ∈ g.siblings i, u.tint a = u.tint b) ∨
    B.FixedOut name i (g.siblings i) (g.weights i)

theorem Grouped.coarser {v : Front X} (h : g.Grouped u) (r : u.Refines v) :
    g.Grouped v := by
  intro i
  rcases h i with ⟨low,same⟩|high
  · exact .inl ⟨low,fun a ha b hb => r.same _ _ (same a ha b hb)⟩
  · exact .inr high

theorem pending (g : Copies V B name) (acc : V.Accurate u)
    (picked : B.Possible i j) : ∃ x ∈ g.siblings i, u.keep x = true := by
  obtain ⟨x,hx,_,_,xs,t⟩ := g.neighbors picked
  exact ⟨x,hx,acc.live _ _ xs t⟩

theorem pending_each (g : Copies V B name) (acc : V.Accurate u)
    (picked : B.Possible i j) (low : B.FixedIn name i (g.siblings i) (g.weights i))
    (x : X) (hx : x ∈ g.siblings i) : u.keep x = true := by
  obtain ⟨_,r⟩ := picked
  have alt := (g.any r hx (low.1 _ hx)).reverse
  obtain ⟨_,_,_,t⟩ := g.isolate ⟨_,alt⟩
  exact acc.live _ _ _ t.reverse

theorem colors (g : Copies V B name) (acc : V.Accurate u)
    (picked : B.Possible i j) (l : Mark u (g.siblings i) E) (r : Mark u (g.siblings j) F) :
    ∀ D, E = some D → F ≠ some D := by
  intro D e f
  obtain ⟨x,hx,y,hy,_,t⟩ := g.neighbors picked
  have req := acc.request t
  exact req.2.2 ((l.unique e _ hx req.1).trans (r.unique f _ hy req.2.1).symm)

theorem untouched (g : Copies V B name) (acc : V.Accurate u)
    (old : B.Possible i (name y)) (tag : Mark u (g.siblings i) E) :
    E ≠ some (u.tint y) := by
  intro e
  obtain ⟨x,hx,_,t⟩ := g.isolate old
  have req := acc.request t
  exact req.2.2 (tag.unique e _ hx req.1)

theorem mixed (g : Copies V B name) (acc : V.Accurate u)
    (picked : B.Possible i j) (low : B.FixedIn name i (g.siblings i) (g.weights i))
    (same : ∀ a ∈ g.siblings i, ∀ b ∈ g.siblings i, u.tint a = u.tint b)
    (tag : Mark u (g.siblings i) E) : Impact B.A (u.lift name) i (E.map name) := by
  have active := g.pending_each acc picked low
  constructor
  · intro r s eq
    rw [low.2 r,low.2 s]
    exact sum_congr rfl fun x hx => by rw [eq _ (Front.lifted_keep (active _ hx) _)]
  · intro r C onC nz
    cases tag with
    | several a b l h _ _ diff => exact (diff (same _ l _ h)).elim
    | single D uniform =>
      by_contra bad
      apply nz
      rw [low.2]
      refine sum_eq_zero fun x hx => ?_
      have z : B.A r (name x) = 0 := by
        by_contra ne
        have keep := active x hx
        have e := onC _ (Front.lifted_keep keep _) ne
        rw [Front.lifted_tint g.injective,uniform x hx keep] at e
        exact bad (congrArg some e)
      rw [z,mul_zero]

theorem impact (g : Copies V B name) (acc : V.Accurate u) (grouped : g.Grouped u)
    (picked : B.Possible i j) (tag : Mark u (g.siblings i) E) :
    Impact B.A (u.lift name) i (E.map name) := by
  rcases grouped i with ⟨low,common⟩|high
  · exact g.mixed acc picked low common tag
  cases tag with
  | single D same =>
    obtain ⟨x,hx,k⟩ := g.pending acc picked
    have eq : name D = (u.lift name).tint (name x) := by
      rw [Front.lifted_tint g.injective,same x hx k]
    rw [Option.map_some,eq]
    exact .twin (Front.lifted_keep k _) (fun a => (high.1 _ hx a).symm)
  | several a b l r ka kb diff =>
    have ne : (u.lift name).tint (name a) ≠ (u.lift name).tint (name b) := by
      rw [Front.lifted_tint g.injective,Front.lifted_tint g.injective]
      exact g.injective.ne diff
    exact .twins (Front.lifted_keep ka _) (Front.lifted_keep kb _) ne
      (fun z => (high.1 _ l z).symm) (fun z => (high.1 _ r z).symm)

end Copies
end GMP.Panels.Board
