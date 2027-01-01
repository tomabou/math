import FastLDMI.HI.Mutation

/-!
# The two-row matrix update

The only old rows modified on the inside are those meeting the chosen
exit. They belong to X and hence were unlabelled. Old inactive rows
outside the branches were already disjoint from the retired entrance.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Field K] {B C : Board T I R K} {d : ℕ}
    {a b c e f g i j r u v : V T I R} {H X Y : Finset (V T I R)}
    {p : V T I R → V T I R}

structure Sparse (B C : Board T I R K) (H X : Finset (V T I R))
    (b r c g : V T I R) : Prop where
  ins : Insertion B.matrix H b r c g
  table : C.matrix = insertPair B.matrix H b r c g
  bud : b ∉ B.known
  tip : r ∉ B.known
  freeB : b ∉ H
  freeR : r ∉ H
  parent : c ∈ B.active
  touched : ∀ i ∈ H, Edge B.matrix c i → i ∈ X
  hidden : ∀ i ∈ B.assigned, i ∉ B.active → i ∉ H → B.matrix g i = 0

namespace Sparse
variable (s : Sparse B C H X b r c g)
include s

theorem inner (hi : i ∈ H) : i ≠ b ∧ i ≠ r :=
  ⟨fun h => s.freeB (h ▸ hi),fun h => s.freeR (h ▸ hi)⟩

theorem original (hi : i ∈ B.known) : i ≠ b ∧ i ≠ r :=
  ⟨fun h => s.bud (h ▸ hi),fun h => s.tip (h ▸ hi)⟩

theorem alt : Alt C.matrix := by rw [s.table]; exact s.ins.after_alt

theorem common : Edge C.matrix b r := by
  rw [Edge,s.table,s.ins.bt]
  exact one_ne_zero

theorem bud_edge (ib : i ≠ b) (ir : i ≠ r) :
    Edge C.matrix b i ↔ i ∉ H ∧ Edge B.matrix g i := by
  rw [Edge,Edge,s.table,s.ins.bud_row ib ir]
  by_cases m : i ∈ H
  · simp [m]
  simp [m]
  exact fun _ => s.ins.cross

theorem tip_edge (ib : i ≠ b) (ir : i ≠ r) :
    Edge C.matrix r i ↔ i ∈ H ∧ Edge B.matrix c i := by
  rw [Edge,Edge,s.table,s.ins.tip_row ib ir]
  by_cases m : i ∈ H <;> simp [m]

theorem tip_shut (edge : Edge C.matrix r i) : i = b ∨ i ∈ H ∧ i ∈ X := by
  by_cases eq : i = b
  · exact .inl eq
  obtain ⟨m,e⟩ := (s.tip_edge eq (s.alt.ne edge).symm).mp edge
  exact .inr ⟨m,s.touched _ m e⟩

theorem retired (edge : Edge C.matrix g i) : i = r ∨ i ∈ H := by
  by_cases ir : i = r
  · exact .inl ir
  refine .inr ?_
  obtain ⟨gb,gr⟩ := s.inner s.ins.inner
  by_cases ib : i = b
  · subst i
    exact False.elim (((s.bud_edge gb gr).mp (s.alt.flip edge)).1 s.ins.inner)
  by_contra n
  rw [Edge,s.table,s.ins.retired gb gr ib ir n] at edge
  exact edge rfl

theorem stable (hi : i ∈ H) (hj : j ∈ H) : C.matrix i j = B.matrix i j := by
  obtain ⟨ib,ir⟩ := s.inner hi
  obtain ⟨jb,jr⟩ := s.inner hj
  rw [s.table]
  exact s.ins.unchanged ib ir jb jr (iff_of_true hi hj)

theorem changed (hi : i ∈ H) (hj : j ∈ B.known) (edge : Edge C.matrix j i) :
    Edge B.matrix j i ∨ Edge B.matrix j g := by
  by_cases k : j ∈ H
  · exact .inl (by rw [Edge,← s.stable k hi]; exact edge)
  by_cases z : B.matrix j g = 0
  · obtain ⟨ib,ir⟩ := s.inner hi
    obtain ⟨jb,jr⟩ := s.original hj
    have t := s.alt.flip edge
    rw [Edge,s.table,s.ins.corrected ib ir jb jr hi k,s.ins.alt.skew g j,z,
      neg_zero,mul_zero,zero_div,sub_zero] at t
    exact .inl (s.ins.alt.flip t)
  exact .inr z

theorem nohit (m : i ∉ X) : i ∈ H → B.matrix c i = 0 :=
  fun hi => by_contra fun e => m (s.touched _ hi e)

theorem stationary (hi : i ∈ B.known) (m : i ∉ X) (hide : i ∉ H → B.matrix g i = 0)
    (jb : j ≠ b) (jr : j ≠ r) : C.matrix i j = B.matrix i j := by
  obtain ⟨ib,ir⟩ := s.original hi
  rw [s.table,s.ins.old ib ir jb jr]
  have zero : inside B.matrix H c i = 0 := by
    unfold inside
    split
    · rw [s.nohit m ‹_›]; simp
    rfl
  have off : outside B.matrix H c g i = 0 := by
    unfold outside
    split
    · rfl
    rw [hide ‹_›]; simp
  rw [zero,off]
  simp

theorem blank (hi : i ∈ B.known) (m : i ∉ X) (hide : i ∉ H → B.matrix g i = 0) :
    C.matrix i b = 0 ∧ C.matrix i r = 0 := by
  obtain ⟨ib,ir⟩ := s.original hi
  constructor
  · by_contra hit
    obtain ⟨n,k⟩ := (s.bud_edge ib ir).mp (s.alt.flip hit)
    exact k (hide n)
  by_contra hit
  obtain ⟨k,l⟩ := (s.tip_edge ib ir).mp (s.alt.flip hit)
  exact m (s.touched _ k l)

theorem mutation (fr : Forest B d) (fresh : Disjoint B.assigned X) :
    Mutation B C X {r} := by
  refine ⟨s.alt,?_,?_,?_,?_⟩
  · intro i hi ni j hj nj
    obtain ⟨ib,ir⟩ := s.original hi
    obtain ⟨jb,jr⟩ := s.original hj
    rw [s.table]
    exact (s.ins.fixed ib ir jb jr (s.nohit ni) (s.nohit nj)).symm
  · intro i hi j n hit
    have m := disjoint_left.mp fresh hi
    by_cases gj : Edge B.matrix g i
    · exact ⟨g,disjoint_right.mp fresh (s.touched _ s.ins.inner s.ins.cross),fr.alt.flip gj⟩
    have hide : i ∉ H → B.matrix g i = 0 := fun _ => not_not.mp gj
    obtain ⟨a,z⟩ := s.blank (fr.marked hi) m hide
    have jb : j ≠ b := fun eq => hit (eq.symm ▸ a)
    have jr : j ≠ r := fun eq => hit (eq.symm ▸ z)
    rw [Edge,s.stationary (fr.marked hi) m hide jb jr] at hit
    exact ⟨j,n,hit⟩
  · intro t ht i hi n
    rw [mem_singleton.mp ht]
    by_contra edge
    rcases s.tip_shut edge with eq|k
    · exact s.bud (eq ▸ hi)
    exact n k.2
  intro i hi quiet j
  have m := disjoint_left.mp fresh hi
  have hide := s.hidden _ hi quiet
  obtain ⟨a,z⟩ := s.blank (fr.marked hi) m hide
  have zero : ∀ x ∉ B.known, B.matrix i x = 0 := by
    intro x n
    by_contra hit
    exact n (B.mem_block.mp (fr.quiet _ hi quiet _ hit)).1
  by_cases jb : j = b
  · rw [jb,a,zero _ s.bud]
  by_cases jr : j = r
  · rw [jr,z,zero _ s.tip]
  exact s.stationary (fr.marked hi) m hide jb jr

end Sparse
end FastLDMI.HI
