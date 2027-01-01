import FastLDMI.HI.Capacity

/-!
# Table invariants and the finite reserve

Insertion times are fixed by the order in which the spare bank is
consumed. Each old tip is inactive, so its row is frozen. The width
of the new row is bounded by its bud and two old endpoints.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K] {B C : Board T I R K} {d : ℕ}
    {a b c e f g i u v x y z : V T I R} {H X Y P Q D L M : Finset (V T I R)}
    {j : R} {k : I} {A : Mat (Axes T I) K} {time : R → ℕ}

def ZeroRow (M : Mat (V T I R) K) (x : V T I R) := ∀ y, M x y = 0

def Thin (M : Mat (V T I R) K) (j : R) :=
  ∃ g h, ∀ y, Edge M (tip j) y → y = bud j ∨ y = g ∨ y = h

def Later (B C : Board T I R K) (time : R → ℕ) :=
  ∀ i ∈ B.used, ∀ j ∈ C.used, j ∉ B.used → time i < time j

structure Store (A : Mat (Axes T I) K) (B : Board T I R K) (time : R → ℕ) : Prop where
  same : Same A B.matrix B.used
  bank : Reserve B.matrix B.used time
  spare : ∀ j ∉ B.used, ZeroRow B.matrix (bud j) ∧ ZeroRow B.matrix (tip j)
  thin : ∀ j ∈ B.used, Thin B.matrix j

omit [Fintype I] [Fintype R] in
theorem Sparse.zero (patch : Sparse B C H X b i c g)
    (ib : x ≠ b) (ir : x ≠ i) (z : ZeroRow B.matrix x) :
    ZeroRow C.matrix x := by
  have in0 : inside B.matrix H c x = 0 := by
    simp [inside,patch.ins.alt.skew c x,z c]
  have out0 : outside B.matrix H c g x = 0 := by
    simp [outside,patch.ins.alt.skew g x,z g]
  intro y
  by_cases yb : y = b
  · rw [yb,patch.alt.skew,patch.table,patch.ins.bud_row ib ir]
    simp [patch.ins.alt.skew g x,z g]
  by_cases yi : y = i
  · rw [yi,patch.alt.skew,patch.table,patch.ins.tip_row ib ir]
    simp [patch.ins.alt.skew c x,z c]
  rw [patch.table,patch.ins.old ib ir yb yi,z y,in0,out0]
  simp

namespace Event
variable (s : Event B d C H e a)
include s

theorem same (m : Same A B.matrix B.used) : Same A C.matrix C.used := by
  cases s with
  | discover h t => exact m.insert (h.double_raised t).patch.ins t
  | merge => exact m
  | tie h t k p => exact m.insert (h.tie_patch t k p).ins t

theorem preserve (z : ZeroRow B.matrix x)
    (n : ∀ j ∈ C.used, j ∉ B.used → x ≠ bud j ∧ x ≠ tip j) : ZeroRow C.matrix x := by
  cases s with
  | discover h t =>
    obtain ⟨u,v⟩ := n _ (mem_insert_self ..) t
    exact (h.double_raised t).patch.zero u v z
  | merge => exact z
  | tie h t k p =>
    obtain ⟨u,v⟩ := n _ (mem_insert_self ..) t
    exact (h.tie_patch t k p).zero u v z

theorem new_row (m : j ∈ C.used) (t : j ∉ B.used) :
    Edge C.matrix (tip j) (bud j) ∧ Thin C.matrix j := by
  cases s with
  | @discover k c g u r h f =>
    have eq := (mem_insert.mp m).resolve_right t
    subst j
    have q := (h.double_raised f).patch
    refine ⟨q.alt.flip q.common,g,u,?_⟩
    intro y hit
    exact (q.tip_shut hit).imp_right (fun k => by simpa only [mem_insert,mem_singleton] using k.1)
  | merge => exact (t m).elim
  | @tie u v c P Q r g h f hg pg =>
    have eq := (mem_insert.mp m).resolve_right t
    subst j
    have q := h.tie_patch f hg pg
    obtain ⟨l,hl,pl⟩ := h.fork.right.first (h.flip.nonempty rfl)
    refine ⟨q.alt.flip q.common,g,l,?_⟩
    intro y hit
    by_cases yb : y = bud r
    · exact .inl yb
    obtain ⟨mem,ed⟩ := (q.tip_edge yb (q.alt.ne hit).symm).mp hit
    exact .inr (h.two_rows hg pg hl pl mem ed)

theorem tip_row (m : j ∈ B.used) : C.matrix (tip j) = B.matrix (tip j) := by
  obtain ⟨assigned,no⟩ := s.advance.old.tips _ m
  exact funext (s.advance.fixed _ assigned no)

theorem store (old : Store A B time) (inj : Function.Injective time)
    (latest : Later B C time) : Store A C time := by
  refine ⟨s.same old.same,⟨fun _ _ _ _ eq => inj eq,?_,?_⟩,?_,?_⟩
  · intro j m
    by_cases k : j ∈ B.used
    · rw [Edge,s.tip_row k]; exact old.bank.contact _ k
    exact (s.new_row m k).1
  · intro i hi j hj lt
    have former : i ∈ B.used := by
      by_contra n
      by_cases l : j ∈ B.used
      · exact lt.not_ge (latest _ l _ hi n).le
      cases s with
      | discover | tie =>
        have k := ((mem_insert.mp hi).resolve_right n).trans
          ((mem_insert.mp hj).resolve_right l).symm
        exact lt.ne (congrArg time k)
      | merge => exact n hi
    rw [s.tip_row former]
    by_cases k : j ∈ B.used
    · exact old.bank.later _ former _ k lt
    obtain ⟨l,r⟩ := old.spare _ k
    rw [old.same.alt.skew (tip i) (bud j),old.same.alt.skew (tip i) (tip j),
      l (tip i),r (tip i),neg_zero]
    exact ⟨rfl,rfl⟩
  · intro j m
    obtain ⟨l,r⟩ := old.spare j (fun k => m (s.used k))
    have ne : ∀ i ∈ C.used, j ≠ i := fun _ q eq => m (eq.symm ▸ q)
    exact ⟨s.preserve l (fun i q _ => by simp [bud,tip,ne _ q]),
      s.preserve r (fun i q _ => by simp [bud,tip,ne _ q])⟩
  intro j m
  by_cases k : j ∈ B.used
  · obtain ⟨l,r,w⟩ := old.thin _ k
    exact ⟨l,r,fun y ed => w _ (by rw [Edge,s.tip_row k] at ed; exact ed)⟩
  exact (s.new_row m k).2

end Event
end FastLDMI.HI
