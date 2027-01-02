import NR15.Root.DfsPaid
import NR15.Root.ScanSplit

/-! Directed edges between the physical marks of reached components. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew NR53.Skew.Hubs Finset Matrix NR15.Run
namespace M1
open NR15.Root.Flag.Topology NR53.Front
variable {F H U : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {k l : H} {i j : Fin n} {x : Data F} {u : Desk F}
  {a b : ℕ}

def len (z : MapData F) := z.1.1.1
def size (z : MapData F) := len z * z.1.1.2
def ticks (z : MapData F) := len z + size z + size z
def hit (z : MapData F) (d : Bool) (t : ℕ) : Punch :=
  let p := Path.pair d (len z) t
  (Path.lamp z p.1 p.2,Front.markAt z p.1,Front.markAt z p.2)
def pulse (z : MapData F) (t : ℕ) : Punch :=
  if t < len z then (decide (rateAt z t ≠ 0),len z,markAt z t)
  else if t < len z + size z then hit z false (t-len z)
  else hit z true (t-(len z+size z))
def table (z : MapData F) := graph (ticks z) (pulse z)
def order (z : MapData F) := Topology.sorted (ticks z) (len z) (pulse z)
def live (_g : Guide E) (i : Fin n) := ¬E.dark (R.ofAxis i)
def rim (g : Guide E) (j : ℕ) := ∃ i, live g i ∧ (g.point i).val = j
def line (g : Guide E) (a b : ℕ) :=
  ∃ i j, Path.Throw g i j ∧ (g.point i).val = a ∧ (g.point j).val = b

theorem iff_hit (p : InputOK R x) (z : Shows (x,u) g) {t : ℕ} {v : Bool}
    (w : t < size (x,u)) (l : hit (x,u) v t = (true,a,b)) : line g a b := by
  have y : len (x,u) = n := p.length
  rw [size,y] at w
  obtain ⟨m,r⟩ := Path.bounds (flag:=v) p.bound w
  let i : Fin n := ⟨_,m⟩
  let j : Fin n := ⟨_,r⟩
  unfold hit at l
  rw [y] at l
  obtain ⟨w,e⟩ := Prod.mk.inj l
  exact ⟨i,j,(Path.flash p z).mp w,(z.pin _).symm.trans (Prod.mk.inj e).1,
    (z.pin _).symm.trans (Prod.mk.inj e).2⟩

theorem bright (p : InputOK R x) (z : Shows (x,u) g)
    (h : Edge (table (x,u)) a b) :
    (a = n ∧ rim g b) ∨ line g a b := by
  obtain ⟨t,v,r⟩ := (graph_edge _).mp h
  unfold pulse at r
  unfold ticks at v
  split at r
  next y =>
    rw [show len (x,u) = n from p.length] at y r
    let i : Fin n := ⟨t,y⟩
    obtain ⟨v,m⟩ := Prod.mk.inj r
    obtain ⟨e,q⟩ := Prod.mk.inj m
    exact .inl ⟨e.symm,i,Path.motion.mp (by rw [← z.speed]; exact of_decide_eq_true v),
      (z.pin i).symm.trans q⟩
  next y =>
    split at r
    all_goals exact .inr (iff_hit p z (by omega) r)

theorem all_rim (p : InputOK R x) (z : Shows (x,u) g)
    (h : rim g b) : Edge (table (x,u)) n b := by
  obtain ⟨i,m,rfl⟩ := h
  have w : len (x,u) = n := p.length
  refine (graph_edge _).mpr ⟨i.val,by unfold ticks; rw [w]; omega,?_⟩
  simp [pulse,w,i.isLt,z.speed,z.pin,Path.motion.mpr m]

theorem any_line (p : InputOK R x) (z : Shows (x,u) g)
    (h : line g a b) : Edge (table (x,u)) a b := by
  obtain ⟨i,j,u',rfl,rfl⟩ := h
  obtain ⟨_,m⟩ := p.mono
  have t := Path.colored_contact p.color m u'.2.2
  have v : i.val < x.1.2 ∨ j.val < x.1.2 := by
    by_contra! y
    simp [side,Nat.not_lt_of_le y.1,Nat.not_lt_of_le y.2] at t
  have w : len (x,u) = n := p.length
  have e (d : Bool) (t : ℕ) (h : Path.pair d n t = (i.val,j.val)) :
      hit (x,u) d t = (true,(g.point i).val,(g.point j).val) := by
    simp [hit,w,h,(Path.flash p z).mpr u',z.pin]
  have s : size (x,u) = n*x.1.2 := by rw [size,w]
  apply (graph_edge _).mpr
  rcases v with v|v
  · obtain ⟨t,m,y,r⟩ := Path.in_range j.isLt v
    refine ⟨n+size (x,u)+t,by unfold ticks; omega,?_⟩
    rw [pulse,w,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]
    exact e _ _ (by simp [Path.pair,y,r])
  obtain ⟨t,m,y,r⟩ := Path.in_range i.isLt v
  refine ⟨n+t,by unfold ticks; omega,?_⟩
  rw [pulse,w,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
  exact e _ _ (by simp [Path.pair,y,r])

end M1
end NR15.Root.Flag
