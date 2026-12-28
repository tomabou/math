import GMP.Near.Partition.Few

/-!
# The two kinds of small registrations

At a first-coordinate terminal the depth is fixed. A given row can
therefore publish that terminal at most once per mark and host role.
At a second-coordinate terminal the row of the second sheet is
already unique, leaving only the constant number of offer slots.
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Archive GMP.Reduction.ArrayCode

def depth {k : ℕ} (z : First k) (i : ℕ) := (i%z.L/5)%(z.x.H+1)
def marker {k : ℕ} (z : First k) (i : ℕ) := (i%z.L/5)/(z.x.H+1)
def digit {k : ℕ} (z : First k) (i : ℕ) := marker z i*5+(i%z.L)%5

variable {k i j : ℕ} {z : Both k} {f : Bool} {u : Typed.Vertex}

theorem step_lt (z : First k) (i : ℕ) : i%z.L/5 < steps (arity k) z.x.H :=
  Archive.idiv (Archive.imod i (stations_pos ..)) (by decide : 0 < 5)

theorem digit_lt (z : First k) (i : ℕ) : digit z i < arity k*5 :=
  pack_lt (Archive.idiv (step_lt z i) (Nat.succ_pos _)) (Nat.mod_lt _ (by decide : 0 < 5))

theorem by_depth {z : First k} (r : i/z.L = j/z.L) (d : depth z i = depth z j)
    (a : digit z i = digit z j) : i = j := by
  have lt (p) : p%5 < 5 := Nat.mod_lt _ (by decide)
  have mark := congrArg (·/5) a
  have lane := congrArg (·%5) a
  simp only [digit,pair_div _ (lt _),pair_mod _ (lt _)] at mark lane
  exact reconstruct r (reconstruct (reconstruct (d := z.x.H+1) mark d) lane)

theorem Land.early (l : Land f z i u) (h : StoredBoth f z) (hi : i < secondSize k z.1)
    (tag : u.2.1 = 33) :
    Touch z.1.1.config z.1.2 u.1 (i/z.1.L) ∧ depth z.1 i = z.x.dep u.1.1 := by
  rcases l with rfl|⟨enabled,rfl⟩|⟨_,c,o⟩
  · contradiction
  · have lt : i/z.1.L < z.1.1.M := Archive.idiv hi (stations_pos ..)
    have row := h.first.loaded lt
    have e : Early f z.x (z.1.2.entry (i/z.1.L)) (atStop f z i).1 :=
      (h.first.scan hi).direct.mp enabled
    have p := e.1.1.2
    refine ⟨⟨lt.trans_eq h.first.sheet.size.symm,p.2.2.1,e.2.terminal,p.2.2.2,
      early_touched e row⟩,?_⟩
    have positive := h.first.built.sound.tree.reg.positive p.1.1
    change depth z.1 i = z.x.dep (Visit.cell z.x (atStop f z i).1).1
    rw [terminal_host _ _ e.2.terminal]
    exact (row.index.tower_live h.first.built.sound.toReady h.first.built.fit
      (step_lt z.1 i) positive.ne').2.symm
  have := offer_range o (h.loaded hi) h.built.sound
  omega

theorem Land.fresh (l : Land f z i u) (h : StoredBoth f z) (hi : i < secondSize k z.1)
    (big : 32 ≤ u.2.1) (other : u.2.1 ≠ 33) :
    Touch z.1.1.config z.2 u.1 i := by
  rcases l with rfl|⟨_,rfl⟩|⟨_,c,o⟩
  · contradiction
  · contradiction
  obtain ⟨good,same,t⟩ := o.descriptor (h.loaded hi) h.built.sound
  exact ⟨hi.trans_eq h.sheet.size.symm,good,(t.resolve_left (not_lt.mpr big)).2,same,
    o.sparse (h.loaded hi) h.built.sound big⟩

theorem by_station (h : StoredBoth f z) (big : 32 ≤ u.2.1) (S : Finset ℕ)
    (ok : ∀ i ∈ S, i < secondSize k z.1 ∧ Land f z i u) :
    S.card ≤ (z.1.1.config.G+z.1.1.config.G)*(arity k*5) := by
  by_cases tag : u.2.1 = 33
  · have yes (i) (hi : i ∈ S) := (ok i hi).2.early h (ok i hi).1 tag
    have count := by_digit S (·/z.1.L) (digit z.1) (arity k*5)
      (fun i _ => digit_lt z.1 i)
      (fun i hi j hj r => by_depth r ((yes i hi).2.trans (yes j hj).2.symm))
    refine count.trans (Nat.mul_le_mul_right _ (h.first.built.few (q := u.1) _ ?_))
    intro r hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    exact (yes i hi).1
  have few := h.built.few (q := u.1) S
    (fun i hi => (ok i hi).2.fresh h (ok i hi).1 big tag)
  exact few.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (arity_pos k) (by decide)))

end GMP.Near.Partition
