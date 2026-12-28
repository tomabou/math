import GMP.Cluster.Rake.Frame

/-!
# Initial active slots from a binary tree with a dummy root edge
-/

namespace GMP.Cluster.Rake

structure Base (N : ℕ) (f : Shape) : Prop extends Rooted (N+1) f where
  entry : (f 1).left = 2
  noFork : (f 1).right = 0

def startSlot (f : Shape) (x : ℕ) : Stub :=
  (x,(f (x+1)).left - 1,(f (x+1)).right - 1)

def start (N : ℕ) (f : Shape) : Slots :=
  fun x => if 1 ≤ x ∧ x ≤ N then startSlot f x else (0,0,0)

def leafLabel (f : Shape) (x : ℕ) : Band :=
  ⟨if x = 1 then 0 else (f (x+1)).parent,
    if (startSlot f x).left = 0 then 0 else x+1,{x}⟩

variable {N x y : ℕ} {f : Shape}

theorem start_at (f : Shape) (hx : Valid N x) : start N f x = startSlot f x :=
  ite_eq_left hx

theorem start_live : Live (start N f) x ↔ Valid N x := by
  unfold Live start
  split
  · next ok => exact iff_of_true ok.1 ok
  next bad => exact iff_of_false (Nat.lt_irrefl 0) bad

theorem Base.top (h : Base N f) : Valid (N+1) 1 :=
  ⟨le_rfl,(show 1 ≤ 2 from by decide).trans h.size⟩

theorem dest (hx : Valid N x) : Valid (N+1) (x+1) := ⟨by omega,Nat.succ_le_succ hx.2⟩

theorem Base.rise (h : Base N f) (hx : Valid N x) :
    Valid (N+1) (f (x+1)).parent ∧ (f (x+1)).parent < x+1 ∧
    points f (f (x+1)).parent (x+1) := h.parent (dest hx) (Nat.succ_lt_succ hx.1)

theorem Base.dummy (h : Base N f) (hx : Valid N x) :
    (f (x+1)).parent = 1 ↔ x = 1 := by
  rw [← h.points_iff h.top (dest hx) (Nat.succ_lt_succ hx.1),points,h.entry,h.noFork]
  omega

theorem Base.link (h : Base N f) (hx : Valid N x) :
    Child (start N f) x y ↔ points f (x+1) (y+1) := by
  rw [Child,and_iff_right (start_live.mpr hx),start_at f hx]
  change (0 < y ∧ (y = (f (x+1)).left-1 ∨ y = (f (x+1)).right-1)) ↔ _
  constructor
  · intro ok
    unfold points
    omega
  intro pt
  have lt := (h.enters (dest hx) pt).1
  unfold points at pt
  omega

theorem Base.child (h : Base N f) (hx : Valid N x) (hy : Valid N y) :
    Child (start N f) x y ↔ (f (y+1)).parent = x+1 :=
  (h.link hx).trans (h.points_iff (dest hx) (dest hy) (Nat.succ_lt_succ hy.1))

theorem Base.consistent (h : Base N f) (hx : Valid N x) :
    (startSlot f x).consistent := by
  change 0 < (f (x+1)).right-1 → 0 < (f (x+1)).left-1 ∧
    (f (x+1)).left-1 ≠ (f (x+1)).right-1
  rcases h.rules _ (dest hx) with ⟨_,r,_⟩|⟨l,_,_,⟨r,_⟩|⟨_,lt,_⟩⟩ <;> omega

theorem Base.arbor (h : Base N f) : Arbor N (start N f) := by
  have sz := h.size
  refine ⟨start_live.mpr ⟨le_rfl,by omega⟩,fun _ => start_live.mp,?_,?_,?_,?_⟩
  · intro x hx
    rw [start_at f (start_live.mp hx)]
    exact h.consistent (start_live.mp hx)
  · intro x y child
    have v := start_live.mp child.1
    have pt := (h.link v).mp child
    obtain ⟨lo,hi,_⟩ := h.enters (dest v) pt
    have bound := (h.bounds _ (dest v)).2
    exact ⟨by omega,start_live.mpr ⟨by omega,by omega⟩⟩
  · intro y live lo
    have valid := start_live.mp live
    obtain ⟨⟨a,b⟩,_,_⟩ := h.rise valid
    have ne := (h.dummy valid).not.mpr lo.ne'
    refine ⟨(f (y+1)).parent-1,(h.child ⟨by omega,by omega⟩ valid).mpr (by omega)⟩
  intro x z y e e'
  have a := h.enters (dest (start_live.mp e.1)) ((h.link (start_live.mp e.1)).mp e)
  have b := h.enters (dest (start_live.mp e'.1)) ((h.link (start_live.mp e'.1)).mp e')
  exact Nat.succ.inj (a.2.2.1.symm.trans b.2.2.1)

theorem Base.indexed (h : Base N f) : Indexed N N (start N f) := by
  refine ⟨h.arbor,?_,?_⟩
  · intro x hx
    rw [start_at f (start_live.mp hx)]
    exact (start_live.mp hx).2
  intro x hx y hy eq
  rw [start_at f (start_live.mp hx),start_at f (start_live.mp hy)] at eq
  exact eq

theorem Base.count (h : Base N f) : Rake.count N (start N f) = N := by
  have eq : vertices N (start N f) = Finset.Icc 1 N := by
    ext x
    rw [h.arbor.member,start_live,Finset.mem_Icc]
  rw [Rake.count,eq]
  simp

end GMP.Cluster.Rake
