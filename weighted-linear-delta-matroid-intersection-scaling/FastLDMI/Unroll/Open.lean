import FastLDMI.Unroll.State

/-! # Opening a single topmost positive branch -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Unroll
open Polar Arbor
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Input V K} {D : Finset V} {x : Stripe V K} {i j h : V}
  {L M : Matrix V V K} {l : ℤ} {b : Bed V K} {a : V → Twig V K} {f : V → K}

def covers (x : Stripe V K) (h : V) := univ.filter (fun i => x.m i = h)
def opening (x : Stripe V K) (h : V) (b : Bed V K) (a : V → Twig V K) : Stripe V K :=
  ⟨fun i => if x.m i = h then b.m i else x.m i,
   fun i => if x.m i = h then b.q i else x.q i,
   fun i => if x.m i = h then a i else x.nodes i⟩

def restore (x : Stripe V K) (h : V) (L M : Matrix V V K) : Matrix V V K :=
  Matrix.of fun i j => if x.m i = h ∧ x.m j = h then M i j else L i j

def emit (x : Stripe V K) (h : V) (l : ℤ) (f : V → K) (b : Bed V K) : Event V K :=
  ⟨covers x h,h,fun i => if x.m i = h then f i else 0,l,b⟩

structure Opens (P : Input V K) (D : Finset V) (x : Stripe V K)
    (L : Matrix V V K) (h : V) (l : ℤ) (f : V → K) (b : Bed V K)
    (M : Matrix V V K) (a : V → Twig V K) : Prop where
  valid : Valid P D x L
  fixed : x.m h = h
  branch : Branch P (fun j => x.m j = h) h x.q L l f b M
  children : ∀ i, x.m i = h → Real P (region (fun j => x.m j = h) b.m (b.m i))
    (b.m i) b.q M (a (b.m i))
  tag : x.nodes h = .fork l f b a

omit [Fintype V] in
theorem Valid.opens (u : Valid P D x L) (c : x.m h = h)
    (z : x.nodes h = .fork l f b a) : ∃ M, Opens P D x L h l f b M a := by
  have y := u.real h
  unfold group at y
  rw [c,z] at y
  cases y with
  | fork d v => exact ⟨_,u,c,d,v,z⟩

namespace Opens
variable (o : Opens P D x L h l f b M a)
include o
omit [Fintype V]

theorem top : Best P (fun i => x.m i = h) D x.q L := by
  have t : Best P (group x h) D x.q L := o.valid.best h
  unfold group at t
  rwa [o.fixed] at t

theorem sub (u : x.m i = h) : x.m (b.m i) = h := o.branch.low.internal u

theorem project (i : V) : x.m ((opening x h b a).m i) = x.m i := by
  simp only [opening]; split
  next e => exact (o.sub e).trans e.symm
  exact o.valid.fixed i

theorem finer (v : (opening x h b a).m i = (opening x h b a).m j) : x.m i = x.m j := by
  rw [← o.project i,v,o.project]

theorem inside (v : x.m i = h) :
    group (opening x h b a) i = region (fun j => x.m j = h) b.m (b.m i) := by
  ext j
  refine ⟨fun t => ⟨(o.finer t).trans v,?_⟩,?_⟩
  · simpa only [group,opening,if_pos v,if_pos ((o.finer t).trans v)] using t
  exact fun t => by simp only [group,opening,if_pos v,if_pos t.1,t.2]

theorem outside (v : x.m i ≠ h) : group (opening x h b a) i = group x i := by
  ext j
  exact ⟨fun t => o.finer t,fun (k : x.m j = x.m i) => by simp [group,opening,k,v]⟩

theorem fixed_new (i : V) :
    (opening x h b a).m ((opening x h b a).m i) = (opening x h b a).m i := by
  by_cases v : x.m i = h
  · simp only [opening,if_pos v,if_pos (o.sub v),o.branch.low.fixed _ v]
  simp only [opening,if_neg v,o.valid.fixed]

theorem block : LocalTo (opening x h b a).m (restore x h L M) := by
  intro i j v
  unfold restore at v
  rw [of_apply] at v
  split at v
  next p =>
    exact show _ from by
      simp only [opening,if_pos p.1,if_pos p.2]
      exact o.branch.low.block _ _ p.1 p.2 v
  next p =>
    have e := o.valid.block v
    have n : x.m i ≠ h := fun u => p ⟨u,e.symm.trans u⟩
    simp only [opening,← e,if_neg n]

omit o [Field K] in
theorem retained (x : Stripe V K) (b : Bed V K) (a : V → Twig V K) (L M : Matrix V V K)
    (v : x.m i ≠ h) : Agrees (group x i) x.q (opening x h b a).q L (restore x h L M) :=
  ⟨fun _ t => if_neg (fun y => v (t.symm.trans y)),fun _ _ t _ =>
    if_neg (fun y => v (t.symm.trans y.1))⟩

omit o [Field K] in
theorem read_low (x : Stripe V K) (h : V) (b : Bed V K) (a : V → Twig V K)
    (L M : Matrix V V K) (i : V) :
    Agrees (region (fun j => x.m j = h) b.m (b.m i)) b.q (opening x h b a).q L
      (restore x h M L) :=
  ⟨fun _ t => if_pos t.1,fun _ _ t u => if_pos ⟨t.1,u.1⟩⟩

end Opens
end
end FastLDMI.Unroll
