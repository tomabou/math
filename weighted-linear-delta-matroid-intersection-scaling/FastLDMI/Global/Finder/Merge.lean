import FastLDMI.Global.Finder.Context

/-! # Exact child composition at the two ends of a positive branch -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Arms.Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}


open Table

def allOf (a : Arms.Allowed g) (d : Finset V) := ∀ i, a i (cut g i d)

def effective (g : V → G) (R : Tables g K) (B : Matrix V V K) (k : V) (f : V → K) :=
  fuse k (exactRow (join g R).q k f) (tight (join g R).q B)

structure Join (g : V → G) (R : Tables g K) (h : Heads g)
    (B : Matrix V V K) (k : V) (f : V → K) (l : ℤ) : Prop where
  child : ∀ i, (R i).Good (h i)
  alt : Alt B
  price : Respects (-(join g R).q) (join g R).q B
  ready : Ready (join g R).q k f
  pos : 0 < l
  good : ((node g R B k f).rise k l).Good k

namespace Join
variable (u : Join g R h B k f l)
include u

theorem price_map : Preserves (join g R).q (join g R).q (fuse k f B) :=
  fuse_price u.ready u.alt u.price

theorem count : Preserves (fun _ => 1) (fun _ => 1) (effective g R B k f) :=
  fuse_count u.ready.exact.unit (tight_alt u.alt _)

theorem ordinary : (node g R B k f).Ordinary :=
  (ordinary_join (fun i => (u.child i).toOrdinary)).act (fuse_count u.ready.unit u.alt)
    u.price_map

theorem rule :
    probe k ((node g R B k f).rise k l) (allOf a) D r ↔
      Arms.Real (offer h R a) (armsTest h k (effective g R B k f) r) (parts g D) := by
  have safe := fun i => (u.child i).toSafe
  rw [probe_iff u.good]
  constructor
  · rintro ⟨m,j,P,t,x⟩
    obtain ⟨Y,_,w,_,link⟩ := u.ordinary.down j u.pos t
    obtain ⟨Z,v,b⟩ := (safe_join safe).unact w u.price_map
    obtain ⟨H,d,c⟩ := split_tight safe j v
    choose y ray using fun i => (u.child i).full.lines _ ⟨_,j i,d i⟩
    let p : ∀ i, Ports h K i := fun i => ⟨H i,y i,(d i).plane,ray i⟩
    rw [fuse_lead u.ready u.alt u.price] at b
    refine ⟨p,?_,fun i => ⟨m i,j i,d i⟩⟩
    exact (((c.map _).trans b).tests _ _).mpr ((link _).mpr x)
  rintro ⟨p,q,t⟩
  have v := exact_join (R := fun i => (p i).plane) safe (J := D) (fun i => (t i).2.2)
  have b := v.act u.price_map
  rw [fuse_lead u.ready u.alt u.price] at b
  have j : (join g R).legal D := fun i => (t i).2.1
  exact ⟨fun i => (t i).1,j,(u.ordinary.uptest j u.pos b).mp q⟩

theorem decompose (a : Arms.Allowed g) :
    Decomposition Arms.Point.reads
      (proposal k ((node g R B k f).rise k l) (allOf a))
      (tests h K) (offer h R a) (armsTest h k (effective g R B k f)) (parts g) :=
  ⟨fun _ => test_context u.count,fun _ _ _ x y _ => proposal_same x y,fun _ _ => u.rule,
    fun {_ _} n => parts_subset.mpr n,parts_injective _⟩

end Join

end
end FastLDMI.Global.Finder
