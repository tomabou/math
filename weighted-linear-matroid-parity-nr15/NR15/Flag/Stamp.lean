import NR15.Flag.Season
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run NR15.Flag.Numerical
open Vessel Vessel.Win
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F} {p : Size} {J : Relay.Solver F}
    {a : Change d e}
open NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags Module
variable {v : Point c p d K} {w : Point c p e K'}
    {B : Port v} {D : Port w}
abbrev Labels := ℕ × Mem ℕ × Mem ℕ

def focus (x : Cabinet F) (M : Fold.Panel F) :=
  tab 0 (Ridge.extentCount x) (fun i => Bottom.select (M,i))

theorem Port.focus (B : Port v) (q : Fold.Slot (world d)) :
    ∃ i, Bottom.Worth B.base q i ∧ Epoch.focus (world d) (mounted d K) q.val = i.val := by
  rw [Epoch.focus,tab_in _ _ (show q.val < Ridge.extentCount (world d) from q.isLt)]
  exact B.choose q

def stamps (p : Size) (d : Market.Desk F) (K : Grid F) : Labels :=
  (Ridge.duration (Ridge.extentCount (world d)) (total p),
    Ridge.Flock.clocked (world d) 0 (fun _ => 0) (fun _ => 0),focus (world d) (mounted d K))

def labels (p : Size) (d : Market.Desk F) :=
  tab 0 d.n (Zone.physical (total p))
def keys (p : Size) (d : Market.Desk F) :=
  tab 0 d.n (raw (codes p d))
theorem labels_at (p : Size) (d : Market.Desk F) (i : Fin d.n) :
    labels p d i.val = Zone.physical (total p) i.val :=
  tab_in _ _ i.isLt
theorem keys_at (p : Size) (d : Market.Desk F) (i : Fin d.n) :
    keys p d i.val = raw (codes p d) i.val := tab_in _ _ i.isLt

def advance (p : Size) (a : Change d e) (K' : Grid F) (L : Labels) : Labels :=
  (L.1 + Ridge.duration (Ridge.extentCount (world e)) (total p),
    Ridge.Flock.clocked (world e) L.1 (Ridge.create (world d) (world e) a.log).1 L.2.1,
    tab 0 (Ridge.extentCount (world e)) (Ridge.rechoose (Ridge.create (world d) (world e) a.log).1 L.2.2 a.log.1
      (focus (world e) (mounted e K'))))

structure Session (B : Port v) (L : Labels) where
  moment : ℕ
  stamp : Fold.Slot (world d) → ℕ
  pick : Fold.Slot (world d) → Fin d.n
  serial : ∀ q, L.2.1 q.val = stamp q
  index : ∀ q, L.2.2 q.val = (pick q).val
  age : Ridge.Clock B.base stamp L.1
  worth : ∀ q, Bottom.Worth B.base q (pick q)

namespace Session

variable {L : Labels} (s : Session B L)
    (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ)

theorem first (B : Port v) : ∃ s : Session B (stamps p d K), s.moment = 0 ∧ s.stamp = Ridge.slotNo B.base := by
  choose t h b using B.focus
  exact ⟨⟨0,Ridge.slotNo B.base,t,fun q => Ridge.Flock.initial_clock B.base q _,b,
    Ridge.birth v.dims _,h⟩,rfl,rfl⟩

theorem next (g : a.Valid) (D : Port w) :
    ∃ z : Session D (advance p a K' L), z.moment = L.1 ∧
      z.stamp = Ridge.move B.base D.base a.log a.σ L.1 s.stamp ∧
      ∀ i j, Ridge.Lift B.base D.base a.log a.σ i j → z.pick j = a.σ (s.pick i) := by
  obtain ⟨t,b,r,h⟩ := Ridge.next_selection B.base D.base B.inc g.retained B.full D.full D.inc
    s.index s.worth D.focus
  refine ⟨⟨L.1,Ridge.move B.base D.base a.log a.σ L.1 s.stamp,t,?_,?_,?_,b⟩,rfl,rfl,h⟩
  · exact fun z => Ridge.Flock.moved_clock B.base D.base B.inc g.retained B.full D.full z s.serial
  · exact fun q => (tab_in _ _ (show q.val < Ridge.extentCount (world e) from q.isLt)).trans (r q)
  exact Ridge.Clock.next B.base D.base B.inc g.retained s.age w.dims

def scene (s : Session B L) (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ) :
    Win.Scene F d.n d.t.pairs (world d) :=
  ⟨δ,J,mounted d K,_,d.τ,Sum.inl,d.C,B.r,wage d,hue d,B.V,labels p d,L.2.1,L.2.2,
    codes p d,s.stamp,s.pick,B.E,B.ψ,d.source.alt,rank p,radius p,Parameters.spread c p,
    Parameters.large c p,Parameters.work p,Parameters.levels p,s.moment,L.1,
    ⟨s.serial,s.index,v.prices pos B.inc,s.age,B.begins,B.inc,
      Bottom.Pass.Summit.paint_ok _ _,B.walk,v.broad,v.pairs,name_low v,name_injective v,
      B.real,ok,s.worth,labels_at p d,v.timeline B.inc⟩,
    v.small _ (Bottom.Pass.Summit.paint_ok _ _)⟩

theorem moved (g : a.Valid) (D : Port w) :
    ∃ z : Session D (advance p a K' L), Win.Change (s.scene ok pos) (z.scene ok pos)
      a.log a.hit a.σ a.L := by
  obtain ⟨z,h,n,r⟩ := s.next g D
  refine ⟨z,rfl,rfl,h,n,g.retained,r,g.legs p v.table w.table,?_,?_⟩
  · intro i m
    rw [(z.scene ok pos).env.dye _,(s.scene ok pos).env.dye _]
    simp only [g.retained.color i m]
  intro i j h
  exact h.exchange B.base D.base B.inc g.retained D.inc v.broad w.broad B.walk D.walk g.map

end Session
end NR15.Flag.Aux.Epoch
