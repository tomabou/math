import GMP.Near.Visit.Cover

/-!
# First-coordinate visits in top-down order

Each marked rank has H+1 slots. Beyond its last retained ancestor
the slots are empty. Every retained vertex containing any mark is
visited, and repeated visits have different mark indices.
-/

namespace GMP.Near.Visit

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route GMP.Near.Fixed
open GMP.Near.Digits GMP.Near.Jump

def steps (b H : ℕ) := b*(H+1)

def tower (b : ℕ) (y : Request) :=
  let x := y.1
  let i := y.2.2 / (x.H+1)
  let h := y.2.2 % (x.H+1)
  let v := point b y.2.1 i
  if h ≤ x.dep v then seek (x,v,h) else 0

def towerFormula {F : Type} [Field F] [DecidableEq F] (b : ℕ) : Formula F (tower b) := by
  fixed_formula [seekFormula (F := F)]

def Active (x : Frame) (t : Book) (b u : ℕ) :=
  Here x t.1 u ∧ Touched x t.2.1 b (full u)

variable {x : Frame} {R K b u v i j k l m : ℕ} {t : Book}

theorem mark_lt (hj : j < steps b x.H) : j/(x.H+1) < b :=
  (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hj

theorem Index.tower_at (q : Index x R b t) (h : Route.Ready x R K)
    (fit : x.H ≤ x.D^36) (hj : j < steps b x.H)
    (pos : tower b (x,t,j) ≠ 0) :
    AtDepth x.s x.a x.z (point b t (j/(x.H+1))) (j%(x.H+1)) (tower b (x,t,j)) := by
  have loc := q.location h (mark_lt hj)
  simp only [tower] at pos ⊢
  split
  · exact seek_spec h fit loc.live (by assumption)
  next no => exact (pos (ite_eq_right no)).elim

theorem Index.tower_live (q : Index x R b t) (h : Route.Ready x R K)
    (fit : x.H ≤ x.D^36) (hj : j < steps b x.H)
    (pos : tower b (x,t,j) ≠ 0) :
    Active x t b (tower b (x,t,j)) ∧ x.dep (tower b (x,t,j)) = j%(x.H+1) := by
  have p := q.tower_at h fit hj pos
  have loc := q.location h (mark_lt hj)
  exact ⟨⟨⟨p.live,p.above.1.trans loc.owner⟩,_,mark_lt hj,
    (full_iff h).mpr (p.above.owns loc.owns)⟩,p.level⟩

theorem Index.tower_hit (q : Index x R b t) (h : Route.Ready x R K)
    (fit : x.H ≤ x.D^36) (a : Active x t b u) :
    ∃ j < steps b x.H, tower b (x,t,j) = u := by
  obtain ⟨⟨live,own⟩,i,hi,hit⟩ := a
  have loc := q.location h hi
  have up := loc.lowest live own ((full_iff h).mp hit)
  have le : x.dep u ≤ x.dep (point b t i) := h.tree.le_depth live loc.live up
  have level := Nat.lt_succ_of_le (h.height live)
  refine ⟨_,pack_lt hi level,?_⟩
  simp only [tower,pair_div _ level,pair_mod _ level,ite_eq_left le]
  exact (seek_spec h fit loc.live le).unique ⟨live,up,rfl⟩ h.tree.toLinked loc.live

theorem Index.tower_parent (q : Index x R b t) (h : Route.Ready x R K)
    (fit : x.H ≤ x.D^36) (hj : j < steps b x.H)
    (pos : tower b (x,t,j) ≠ 0) (level : 0 < j%(x.H+1)) :
    0 < j ∧ Child x.a x.z (tower b (x,t,j-1)) (tower b (x,t,j)) := by
  have p := q.tower_at h fit hj pos
  have loc := q.location h (mark_lt hj)
  let v := tower b (x,t,j)
  have level' : x.dep v = j%(x.H+1) := p.level
  have nz : x.par v ≠ 0 := by
    intro none
    have zero := (h.tree.depth_root p.live).mpr ((h.tree.root_iff p.live).mp none)
    exact level.ne' (level'.symm.trans zero)
  have edge : Child x.a x.z (x.par v) v := ⟨p.live,Nat.pos_of_ne_zero nz,rfl⟩
  have anc := edge.upper h.tree.toLinked
  have jump := edge.depth_eq h.tree.toLinked
  have sub : j-1 = j/(x.H+1)*(x.H+1)+(j%(x.H+1)-1) := by
    have eq := Nat.div_add_mod j (x.H+1)
    rw [Nat.mul_comm (x.H+1)] at eq
    omega
  have lt := Nat.mod_lt j (Nat.succ_pos x.H)
  have small : j%(x.H+1)-1 < x.H+1 := (Nat.sub_le _ _).trans_lt lt
  have hi := h.tree.le_depth p.live loc.live p.above
  have high : j%(x.H+1)-1 ≤ x.dep (point b t (j/(x.H+1))) :=
    (Nat.sub_le _ _).trans (p.level.symm.trans_le hi)
  have eq : tower b (x,t,j-1) = x.par v := by
    simp only [tower,sub,pair_div _ small,pair_mod _ small,ite_eq_left high]
    apply (seek_spec h fit loc.live high).unique _ h.tree.toLinked loc.live
    exact ⟨anc.1,anc.2.1.trans p.above,by rw [← level',Frame.dep,jump,Nat.add_sub_cancel]⟩
  have pos' := level.trans_le (Nat.mod_le j (x.H+1))
  rw [eq]
  exact ⟨pos',edge⟩

end GMP.Near.Visit
