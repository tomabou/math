import NR53.Jump
import NR53.StageFuel

/-! Interpret a static resolution as a stage of the local clock. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical Stages
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}

namespace Guide
variable (g : Guide E)

theorem at_center (i : I) (h : E.full (R.ofAxis i)) :
    E.together (R.ofAxis i) (R.ofAxis (g.point i)) := E.atom (g.atPin h)

def who (i : I) := if E.full (R.ofAxis i) then g.point i else R.hub (R.ofAxis i)
def status (i : I) : ℕ := if E.full (R.ofAxis i) then 2 else if E.dark (R.ofAxis i) then 0 else 1

theorem of_who (i : I) : E.together (R.ofAxis i) (R.ofAxis (g.who i)) := by
  unfold who
  split
  · exact g.at_center _ (by assumption)
  · rw [R.own]; exact E.eqv.refl _

theorem agrees (w : E.together (R.ofAxis i) (R.ofAxis j)) :
    g.who i = g.who j ∧ status (E := E) i = status (E := E) j := by
  by_cases v : E.full (R.ofAxis i)
  · simp only [who,status,v,(E.same w).mp v,↓reduceIte]
    exact ⟨g.group.mpr w,trivial⟩
  · simp only [who,point,status,E.singleton w v,and_self]

def stage : Stage I where
  pin := g.who
  level := status (E := E)
  fixed i := (g.agrees (g.of_who i)).1.symm
  common i := (g.agrees (g.of_who i)).2.symm
  max i := by unfold status; split_ifs <;> omega

theorem joined : g.stage.pin i = g.stage.pin j ↔ g.point i = g.point j := by
  rw [point,point,g.group]
  refine ⟨fun h => ?_,fun v => (g.agrees v).1⟩
  change g.who i = g.who j at h
  have e := g.of_who i
  rw [h] at e
  exact E.eqv.trans e (E.eqv.symm (g.of_who j))

theorem hot (i : I) : g.stage.level i = 2 ↔ E.full (R.ofAxis i) := by
  simp only [stage,status]
  split_ifs <;> simp_all

theorem cold (i : I) : g.stage.level i = 0 ↔ E.dark (R.ofAxis i) := by
  have h := E.inactive (k := R.ofAxis i)
  simp only [stage,status]
  split_ifs <;> grind

theorem speed (i : I) :
    g.velocity i = if g.stage.level i = 0 then 0 else
      if g.stage.level i = 2 then (if g.stage.pin i = i then 1 else -1)
      else (if g.stage.pin i = i then -1 else 1) := by
  simp only [velocity,active,stage,status,who]
  have n := E.inactive (k := R.ofAxis i)
  split_ifs <;> grind

theorem decrease {t : ℕ} (q : 0 < t) (h : g.stage.level i = 2) (n : g.stage.pin i ≠ i) :
    g.advance p t i - g.advance p t (g.stage.pin i) < p i - p (g.stage.pin i) := by
  simp [advance,g.speed,g.stage.common,g.stage.fixed,h,n]
  omega

end Guide

/-! The only way to leave the orientation unchanged at an interior
contact is to add a nonzero coefficient with equal effective prices. -/
section
variable {V G : Type} [Fintype V] {C : Family F I V} {S : Hubs C G} {A : S.Resolution}
  {g : Guide E} {w : Guide A} {P : Matrix I I F} {d : I → F}
  {b : Stage I} {limit : I → ℕ}

theorem Guide.identical (s : Scene R B c p u) (h : ¬g.stage.Overtake p) (i : I) :
    g.vec i = axis F i := by
  by_cases z : g.coeff i = 0
  · simp [Guide.vec,z]
  have n : E.full (R.ofAxis i) ∧ i ≠ g.point i := by
    by_contra q
    exact z (by rw [coeff,ite_eq_right q])
  have a : g.vec i (g.point i) ≠ 0 := by simpa [vec,axis,n.2.symm] using z
  have e : g.stage.pin i = g.point i := by simp [stage,who,n.1]
  exact (h ⟨i,(g.hot i).mpr n.1,by rw [e]; exact n.2.symm,
    e.symm ▸ s.uniform g i _ a⟩).elim

structure Retains (g : Guide E) (B : Matrix I I F) (c : I → F)
    (P : Matrix I I F) (d : I → F) : Prop where
  base : ∀ i, g.velocity i ≤ 0 → d i = g.pullRow c i
  edge : ∀ i j, g.velocity i ≤ 0 → g.velocity j ≤ 0 → g.point i ≠ g.point j →
    P i j = g.vec i ⬝ᵥ B *ᵥ g.vec j

theorem Retains.outside (g : Guide E) (B : Matrix I I F) (c : I → F) :
    Retains g B c (g.outside B) (g.pullRow c) :=
  ⟨fun _ _ => rfl,fun _ _ _ _ e => by simp [Guide.outside,e]⟩

theorem retime (next : Scene S P d (g.advance p t) (u-t))
    (eq : w.stage = g.stage) (link : Retains g B c P d)
    (event : g.Event B c p u limit t) (early : ∀ i, t ≠ limit i) :
    g.stage.Overtake (g.advance p t) := by
  by_contra h
  have id := w.identical next (by rwa [eq])
  have y (i) : w.velocity i = g.velocity i := by rw [w.speed,g.speed,eq]
  rcases event with ⟨i,a⟩|⟨i,n,v,e⟩|⟨i,j,a,n,v,e⟩
  · exact early i a
  · have z : d ⬝ᵥ w.vec i ≠ 0 := by rw [id,dot_axis,link.base _ (by omega)]; exact n
    have m := next.unit_base w z
    rw [g.add_base,y] at m
    omega
  · have ni : g.velocity i ≤ 0 := by have := g.possible j; omega
    have nj : g.velocity j ≤ 0 := by have := g.possible i; omega
    have z : w.vec i ⬝ᵥ P *ᵥ w.vec j ≠ 0 := by
      rw [id,id,axis_dot]
      change P i ⬝ᵥ axis F j ≠ 0
      rw [dot_axis,link.edge i j ni nj a]
      exact n
    have w' : w.point i ≠ w.point j := by
      rw [Ne,← w.joined,eq,g.joined]
      exact a
    have m := next.unit_edge w w' z
    rw [g.add_price,y,y] at m
    omega

end

/-! Persistence implies that every unmerged part with an already
rising pin can keep that pin. The pin of a shortening branch cannot
lose all response before the branch is opened. -/
section

def Falling (b : Stage I) (i : I) :=
  (b.level i = 2 ∧ b.pin i ≠ i) ∨ (b.level i = 1 ∧ b.pin i = i)

theorem Guide.falling (g : Guide E) (i : I) : Falling g.stage i ↔ g.active i := by
  rw [← g.falls,g.speed]
  unfold Falling
  have := g.stage.max i
  split_ifs <;> grind

def Prefer (g : Guide E) :=
  ∀ k, E.full k → (∀ l, E.together k l → l = k) →
    E.row k (R.hub k) ≠ 0 → g.pin k = R.hub k

structure Arrives (b : Stage I) (R : Hubs D H) : Prop where
  was : ∀ i, b.pin i = R.hub (R.ofAxis i)
  projects : Projects (Falling b) (R.W univ D.c)

namespace Arrives
variable {b : Stage I} (v : Arrives b R)
include v

theorem level (h : ¬ E.full (R.ofAxis i)) :
    b.level i < 2 ∧ (E.dark (R.ofAxis i) → b.level i = 0) := by
  have z (j) (q : R.ofAxis j = R.ofAxis i) (f : Falling b j)
      (u : j ≠ R.hub (R.ofAxis j) ∨ E.dark (R.ofAxis i)) : False := by
    obtain ⟨x,w,e⟩ := v.projects (axis F j)
    have t := ((E.span x).mp w).2 j (by rwa [q]) (by rwa [q] at u ⊢)
    have a := e j f
    simp [axis,t] at a
  obtain ⟨j,y⟩ := R.exists_tip (R.ofAxis i)
  have n := R.diff j
  have m : b.pin (R.tip j) = b.pin i := by rw [v.was,v.was,y]
  have a : b.level (R.tip j) = b.level i := by rw [← b.common (R.tip j),m,b.common]
  have r : b.level i < 2 := by
    by_contra! c
    have := b.max i
    exact z _ y (.inl ⟨by omega,by rw [v.was]; exact Ne.symm n⟩) (Or.inl n)
  refine ⟨r,fun u => ?_⟩
  by_contra q
  exact z (b.pin i) (by rw [v.was,R.own]) (.inr ⟨by rw [b.common]; omega,b.fixed i⟩)
    (Or.inr u)

theorem normal (e : E.full (R.ofAxis i)) (w : b.level i = 2)
    (s : ∀ l, E.together (R.ofAxis i) l → l = R.ofAxis i) :
    E.row (R.ofAxis i) (R.hub (R.ofAxis i)) ≠ 0 := by
  intro z
  apply E.nonzero e
  apply projects_iff.mp v.projects
  · intro j n
    have m := s _ (E.atom n)
    have q : b.pin j = b.pin i := by rw [v.was,v.was,m]
    exact Or.inl ⟨by rw [← b.common j,q,b.common,w],
      by rw [v.was,m]; rintro rfl'; exact n (rfl' ▸ z)⟩
  · exact fun x d => ((E.span _).mp d).1 _ e

theorem joins {g : Guide E} (pref : Prefer g) : b.Joins g.stage := by
  constructor
  · intro i
    rw [g.joined,v.was,Guide.point,Guide.point,R.own]
  · intro i l
    have n : ¬ E.full (R.ofAxis i) := fun e => l.ne ((g.hot i).mpr e)
    have t := v.level n
    have e := (g.cold i).mp
    exact ⟨by simp [Guide.stage,Guide.who,v.was,n],by
      by_cases h : g.stage.level i = 0
      · exact (t.2 (e h)).le.trans h.ge
      · omega⟩
  · intro k f u s
    have n : E.full (R.ofAxis k) := by
      by_contra y
      have := (v.level y).1; omega
    have m (l) (e : E.together (R.ofAxis k) l) : l = R.ofAxis k := by
      have q : R.hub l ∈ g.stage.part k := by
        rw [g.stage.member,← f,g.joined,Guide.point,Guide.point,R.own]
        exact g.group.mpr (E.eqv.symm e)
      have y := s _ q
      rw [v.was,v.was,R.own] at y
      simpa only [R.own] using congrArg R.ofAxis y
    rw [v.was,← pref _ n m (v.normal n u m)]
    simpa only [Guide.stage,Guide.who,n,↓reduceIte,Guide.point] using f

end Arrives

end

end NR53.Skew.Hubs
