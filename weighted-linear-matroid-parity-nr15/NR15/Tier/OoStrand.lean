import NR15.Tier.OlLevel
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open Recovery.Book Recovery.Book.Double
open Packing.Routes

variable {q : Schedule n u k} {β : Recovery.Book F} {Y : Fin u.1.2.1 → Mem Selector}

variable {L D : Set (Fin n)} {Q R : Tagged F (Fin n) (Fin n)}
  {Θ : Fin n → Tagged F (Fin n) (Fin n)} {d : Option (Fin u.1.2.1)}
  {d₀ : Fin n → Option (Fin u.1.2.1)} {part : Rescan.Period.Partition n}
  {m : ℕ} {B : Recovery.Book F}

variable {C : Mem Card} {p₀ : Mem Pointer} {b₀ : Mem F}
  {l₀ : ℤ} {v : Fin n → F}

open Substitute Substitute.Pool


theorem path_initial {Z : Recovery.Region} {I : Set ℕ} {y : Mem Selector}
    (h : Outlet Q a L ∅ f σ Z β I t)
    (r : Realizes f σ (forget Q) (stars F a L))
    (e : ∀ i ∈ L, y i.val = (m,t)) :
    Strand Q a L f σ Z β I y m := by
  refine ⟨fun i b => by rw [e i b], fun i b _ => ?_⟩
  rw [e i b]
  refine ⟨Q,f,L,∅,fun j => ⟨fun w => ⟨w,?_⟩,And.left⟩,fun _ v => False.elim v,
    r,Extends.refl _ _ _ _,h⟩
  rw [e j w]

namespace Capsule
theorem early
    (g : Outlet Q a L (q.guard w) (payline u (w.val+1)) (voice u)
      (q.side w) β (occupied (w.val+1)) (pageAddress w))
    (p : Realizes (payline u (w.val+1)) (voice u) (forget Q) (stars F a L))
    (e : q.base w = w) (s : (field n u w : Set (Fin n)) = L) :
    Capsule q β Y w Q a L := by
  have t : Offers q.volume w β (q.side w) (q.ptr w) Q a L
      (payline u (w.val+1)) (voice u) := by
    rw [q.low_ptr e]
    intro B eq x c b test
    let z : Book.Argument F := (((q.volume,n),(true,pageAddress w,0),B),x)
    have b₀ : route z = z := route_basic rfl
    have y₀ : (route z).1.2.1.2.1 = pageAddress w := by rw [b₀]
    have e₀ : Set.EqOn β (route z).1.2.2 (occupied (w.val+1)) := by rw [b₀];exact eq
    have k := g z rfl rfl rfl y₀ e₀ c b
    rw [b₀,Schedule.unguarded e] at k
    exact k test (by simp)
  refine ⟨t,⟨Q,payline u (w.val+1),?_⟩,fun h => (h e).elim⟩
  dsimp only
  rw [e,s,←q.side_low e]
  exact ⟨p,Extends.refl _ _ _ _,t⟩

theorem access (e : q.base w ≠ w) (g : Saved q β Y)
    (p : Strand Q a L (payline u (w.val+1)) (voice u) (q.tailSide w) β
      (occupied (w.val+1)) (Y w) w.val) :
    Offers q.volume w β (q.side w) (q.ptr w) Q a L
      (payline u (w.val+1)) (voice u) := by
  have r := p.access (by omega) (g.header w e)
  have l : pageAddress w+1 ∈ occupied (w.val+1) := by
    change 2*w.val+1 < 2*(w.val+1)
    omega
  rw [Set.insert_eq_of_mem l] at r
  rw [q.side_high e,q.high_ptr e]
  exact r

set_option maxHeartbeats 800000 in
theorem extend
    (g : Saved q β Y)
    (o : Outlet Q a L (q.guard w) (payline u (w.val+1)) (voice u)
      (q.side w) β (occupied (w.val+1)) (pageAddress w))
    (p : Realizes (payline u (w.val+1)) (voice u) (forget Q) (stars F a L))
    (e : w.val = x.val+1) (v₀ : q.band x = q.band w)
    (s : (field n u w : Set (Fin n)) = L)
    (d : (field n u x : Set (Fin n)) = D)
    (b : Capsule q β Y x R a D)
    (h : Extends a R Q (payline u (x.val+1)) (payline u (w.val+1)) D L) :
    Capsule q β Y w Q a L := by
  have z : q.base w = q.base x := congrArg q.low v₀.symm
  have ne : q.base w ≠ w := by
    have a₀ : q.base x ≤ x := q.left _
    omega
  rw [q.side_high ne,Schedule.previous_mask e v₀,d] at o
  have sub : occupied (x.val+1) ⊆ occupied (w.val+1) := occupied_mono (by omega)
  have r : Strand Q a L (payline u (w.val+1)) (voice u) (q.tailSide w) β
      (occupied (w.val+1)) (Y w) w.val := by
    by_cases m : q.base x = x
    · rw [ite_eq_left m] at o
      exact path_initial o p (fun i y => g.added w x e v₀ i
        (show i ∈ (field n u w : Set (Fin n)) by rw [s];exact y) (.inl m))
    rw [ite_eq_right m] at o
    have j := (b.path m).keep (Set.eqOn_refl _ _) sub
    rw [show q.tailSide x = q.tailSide w by rw [Schedule.tailSide,Schedule.tailSide,v₀]] at j
    have r₀ : ∀ i ∈ D, Y w i.val = Y x i.val := by
      rw [←d]
      exact g.kept w x e v₀ m
    have r₁ : ∀ i ∈ L, i ∉ D → Y w i.val = (x.val+1,pageAddress w) := by
      rw [←s,←d]
      intro i h v
      exact (g.added _ _ e v₀ i h (.inr v)).trans (congrArg (fun k => (k,pageAddress w)) e)
    exact (show x.val+1 = w.val from e.symm) ▸ j.splice h p o r₀ r₁
  refine ⟨access ne g r,?_,fun _ => r⟩
  obtain ⟨A,f',u₀,y,i⟩ := b.bottom
  refine ⟨A,f',?_⟩
  dsimp only
  rw [z,show q.baseSide w = q.baseSide x by rw [Schedule.baseSide,Schedule.baseSide,v₀]]
  exact ⟨u₀,y.trans h,fun _ p => i _ (p.mono sub)⟩

end Capsule
end Fast
end NR53.Recovery.Mid.Fir
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open Recovery.Book Recovery.Book.Double
open Packing.Routes

variable {q : Schedule n u k} {β : Recovery.Book F} {Y : Fin u.1.2.1 → Mem Selector}

variable {L D : Set (Fin n)} {Q R : Tagged F (Fin n) (Fin n)}
  {Θ : Fin n → Tagged F (Fin n) (Fin n)} {d : Option (Fin u.1.2.1)}
  {d₀ : Fin n → Option (Fin u.1.2.1)} {part : Rescan.Period.Partition n}
  {m : ℕ} {B : Recovery.Book F}

variable {C : Mem Card} {p₀ : Mem Pointer} {b₀ : Mem F}
  {l₀ : ℤ} {v : Fin n → F}

open Substitute Substitute.Pool


namespace Port
theorem capture [NeZero n] (c : Port q β Y w.val part L P A₀ Θ d₀)
    (g : Rising u w.val L P a root f σ v A l₀)
    (b : ValidAt L P f σ) (hv : v a = 1) (saved : Saved q β Y)
    (proof : Clerk q.h (w.val+1) a L
      (physical L (A₀.trans (liftAt A a v hv)) (installed P f A a v)) (some w)) :
    Strong q β Y (w.val+1) a L
      (physical L (A₀.trans (liftAt A a v hv)) (installed P f A a v)) (some w) := by
  refine ⟨proof,Away.refl,g.fold.pointer,?_⟩
  have shot := c.outlet g b hv saved
  have star := proof.star _ _ Matches.all
  have last := (proof.past _ rfl).2
  by_cases s : q.base w = w
  · exact Capsule.early shot star s last
  obtain ⟨x,e,t⟩ := q.predecessor s
  obtain ⟨p,h,d,z⟩ := c.previous g.fold e t
  have v₀ := c.strong (part.name a) h
  rw [p,d] at v₀
  exact Capsule.extend saved shot star e t last z v₀.memo.2.2 (c.extend g hv e t)
end Port

theorem Strong.bare (b : Away u 0 t L) (m : a ∈ L)
    (proof : Clerk q.h t a L (physical L (LinearEquiv.refl _ _) (leaf F f σ a L)) none) :
    Strong q β Y t a L (physical L (LinearEquiv.refl _ _) (leaf F f σ a L)) none := by
  refine ⟨proof,b,?_,Flow.raw _ _ m⟩
  rw [(b.keep q.h m).2.2]
  simp only [slot,run_zero,start,leafPtr,tab_in _ _ (show a.val < u.1.1 by rw [q.h.width];exact a.isLt)]

end Fast
end NR53.Recovery.Mid.Fir
end
