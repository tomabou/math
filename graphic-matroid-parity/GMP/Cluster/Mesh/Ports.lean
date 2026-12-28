import GMP.Cluster.Order.Setup

/-!
# The three incident ranks at each vertex

The first port is the incoming edge. At the dummy leaf, where no edge
enters, the first port is the dummy edge itself. Absent child ports
carry the null rank.
-/

namespace GMP.Cluster.Mesh

open GMP.Cluster.Rake GMP.Cluster.Order

def ports (f : Shape) (x : ℕ) : Ports :=
  if x = 1 then (1,0,0) else (x-1,(f x).left-1,(f x).right-1)

def relabel (g : ℕ → ℕ) (t : Ports) : Ports := (g t.1,g t.2.1,g t.2.2)

def member (t : Ports) (e : ℕ) := e = t.1 ∨ e = t.2.1 ∨ e = t.2.2

structure Good (N : ℕ) (t : Ports) : Prop where
  start : Valid N t.1
  left : t.2.1 ≤ N
  right : t.2.2 ≤ N
  distinct : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ (t.2.1 = t.2.2 → t.2.1 = 0)

variable {N x e i j : ℕ} {f : Shape} {t : Ports} {g : ℕ → ℕ}

theorem ports_ok (h : Base N f) (hx : Valid (N+1) x) : Good N (ports f x) := by
  have sz := h.size
  have past := (h.bounds x hx).2
  have lo := hx.1
  have hi := hx.2
  by_cases one : x = 1
  · rw [ports,ite_eq_left one]
    exact ⟨⟨le_rfl,by change 1 ≤ N; omega⟩,Nat.zero_le _,Nat.zero_le _,by decide⟩
  rw [ports,ite_eq_right one]
  constructor <;> simp only [Valid] <;>
    rcases h.rules x hx with ⟨_,_,_⟩|⟨_,_,_,⟨_,_⟩|⟨_,_,_,_,_⟩⟩ <;> omega

theorem ports_iff (h : Base N f) (hx : Valid (N+1) x) (he : Valid N e) :
    member (ports f x) e ↔ contact f e x := by
  have pos := he.1
  by_cases one : x = 1
  · subst x
    simp only [member,ports,ite_true,contact,eq_comm (a := 1) (b := (f _).parent),
      h.dummy he]
    omega
  have lo := hx.1
  have child := h.points_iff hx (dest he) (Nat.succ_lt_succ pos)
  simp only [member,ports,ite_eq_right one,contact]
  unfold points at child
  omega

theorem Good.bound (h : Good N t) (hit : member t e) : e ≤ N := by
  rcases hit with rfl|rfl|rfl
  · exact h.start.2
  · exact h.left
  exact h.right

theorem bound_zero (hg : Permutes N g) (zero : g 0 = 0) (le : i ≤ N) :
    g i ≤ N := by
  rcases Nat.eq_zero_or_pos i with eq|pos
  · rw [eq,zero]; exact Nat.zero_le _
  exact (hg.maps i ⟨pos,le⟩).2

theorem eq_zero (hg : Permutes N g) (zero : g 0 = 0) (hi : i ≤ N) (hj : j ≤ N) :
    g i = g j ↔ i = j := by
  refine ⟨?_,congrArg _⟩
  intro eq
  rcases Nat.eq_zero_or_pos i with rfl|pi <;> rcases Nat.eq_zero_or_pos j with rfl|pj
  · rfl
  · exact ((hg.maps j ⟨pj,hj⟩).1.not_gt (by omega)).elim
  · exact ((hg.maps i ⟨pi,hi⟩).1.not_gt (by omega)).elim
  exact hg.injective ⟨pi,hi⟩ ⟨pj,hj⟩ eq

theorem Good.relabel (h : Good N t) (hg : Permutes N g) (zero : g 0 = 0) :
    Good N (Mesh.relabel g t) := by
  obtain ⟨a,b,c⟩ := h.distinct
  refine ⟨hg.maps _ h.start,bound_zero hg zero h.left,bound_zero hg zero h.right,
    fun eq => a ((eq_zero hg zero h.start.2 h.left).mp eq),
    fun eq => b ((eq_zero hg zero h.start.2 h.right).mp eq),?_⟩
  intro eq
  have z := c ((eq_zero hg zero h.left h.right).mp eq)
  exact (congrArg g z).trans zero

theorem Good.member_iff (h : Good N t) (hg : Permutes N g) (zero : g 0 = 0)
    (he : Valid N e) : member (Mesh.relabel g t) (g e) ↔ member t e := by
  simp only [member,Mesh.relabel,eq_zero hg zero he.2 h.start.2,eq_zero hg zero he.2 h.left,
    eq_zero hg zero he.2 h.right]

end GMP.Cluster.Mesh
