import FastLDMI.Arms.Circuit

/-! # Contact graph of disjoint saturated components -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s : Finset V} {X : I → Site V K} {D E : Finset I}
    {i j : I}

def arc (B : Matrix V V K) (X : I → Site V K) (i j : I) :=
  i ≠ j ∧ (X i).feeds (X j) B

structure Network (h : V → V) (B : Matrix V V K) (s : Finset V)
    (X : I → Site V K) (D : Finset I) : Prop where
  clean : Clean h B s
  sub : ∀ i ∈ D, (X i).zone ⊆ s
  active : ∀ i ∈ D, (X i).Active h B
  disjoint : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (X i).zone (X j).zone
  orth : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → (X i).orth (X j) B

omit [DecidableEq V] in
theorem Network.restrict (a : Network h B s X D) (m : E ⊆ D) : Network h B s X E :=
  ⟨a.clean,fun _ n => a.sub _ (m n),fun _ n => a.active _ (m n),
    fun _ n _ k => a.disjoint _ (m n) _ (m k),
    fun _ n _ k => a.orth _ (m n) _ (m k)⟩

structure RingChoice (h : V → V) (B : Matrix V V K) (s : Finset V)
    (X : I → Site V K) (D : Finset I) (Y : I → Finset V) : Prop extends Network h B s X D where
  cycle : Circuit (arc B X) D
  local_set : ∀ i ∈ D, Y i ⊆ (X i).zone
  whole : ∀ i ∈ D, Whole h (Y i)
  test : ∀ i ∈ D, ∀ j ∈ D, arc B X i j →
    KernelTest B (Y j) (X j).normal (B (X i).pivot)

omit [DecidableEq V] in
theorem Network.choose (a : Network h B s X D) (cycle : Circuit (arc B X) D) :
    ∃ Y, RingChoice h B s X D Y := by
  classical
  have single (j) : ∃ y, j ∈ D → y ⊆ (X j).zone ∧ Whole h y ∧
      ∀ i ∈ D, arc B X i j → KernelTest B y (X j).normal (B (X i).pivot) := by
    by_cases m : j ∈ D
    · obtain ⟨i,⟨n,t⟩,only⟩ := cycle.incoming _ m
      obtain ⟨y,u,q,k⟩ := (a.active j m).power (B (X i).pivot) t.2
      exact ⟨y,fun _ => ⟨u,q,fun l z w => (only l ⟨z,w⟩).symm ▸ k⟩⟩
    exact ⟨∅,fun b => (m b).elim⟩
  choose Y r using single
  exact ⟨Y,a,cycle,fun _ m => (r _ m).1,fun _ m => (r _ m).2.1,
    fun _ n _ m => (r _ m).2.2 _ n⟩

def piece (s : Finset V) (z : V → K) (i : V) := if i ∈ s then z i else 0

omit [Fintype V] in
theorem piece_supp (s : Finset V) (z : V → K) : Supp s (piece s z) :=
  fun _ e => if_neg e

namespace RingChoice
variable {Y : I → Finset V} {z : V → K} (a : RingChoice h B s X D Y)
include a

omit [DecidableEq V] in
theorem nonempty (m : i ∈ D) : (Y i).Nonempty := by
  obtain ⟨j,⟨n,e⟩,_⟩ := a.cycle.incoming i m
  exact nonempty_of_test (a.test _ n _ m e)

theorem broken (m : i ∈ D) : Broken B (Y i) :=
  a.clean.broken ((a.local_set i m).trans (a.sub i m)) (a.whole i m) (a.nonempty m)

theorem line (m : i ∈ D) : (X i).inside (echo B (Y i) (X i).normal) :=
  Site.Active.inside (a.local_set _ m) ((a.broken m).flat _)

theorem touched (m : i ∈ D) (n : j ∈ D) (e : arc B X i j) :
    (B *ᵥ echo B (Y j) (X j).normal) (X i).pivot ≠ 0 :=
  ((a.broken n).signal _ _).mp (a.test _ m _ n e)

theorem echo_ne (m : i ∈ D) : echo B (Y i) (X i).normal ≠ 0 := by
  obtain ⟨j,⟨n,e⟩,_⟩ := a.cycle.incoming i m
  intro h; exact a.touched n m e (by rw [h,mulVec_zero];rfl)

theorem parts (w : Supp (D.biUnion Y) z) : ∑ i ∈ D, piece (Y i) z = z := by
  classical
  ext v
  rw [Finset.sum_apply]
  by_cases n : v ∈ D.biUnion Y
  · obtain ⟨i,m,k⟩ := mem_biUnion.mp n
    rw [sum_eq_single_of_mem _ m,piece,if_pos k]
    intro j p f
    have u := a.local_set _ m k
    exact if_neg fun l => disjoint_left.mp (a.disjoint _ m _ p f.symm) u (a.local_set _ p l)
  rw [w v n]
  exact sum_eq_zero fun i m => if_neg fun k => n (mem_biUnion.mpr ⟨i,m,k⟩)

end RingChoice
end FastLDMI.Arms
