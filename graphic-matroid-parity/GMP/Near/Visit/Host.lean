import GMP.Near.Visit.Tower

/-!
# Hosting first-coordinate lists

Every host has five cell names. A whole child is hosted at the
parent so both sides have the same top-down catalog schedule.
The list number adds a type in [0,32) to the host and cell name.
-/

namespace GMP.Near.Visit

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route GMP.Near.Fixed

abbrev Host := ℕ × ℕ

def cell (x : Frame) (p : Host) :=
  let u := p.1
  let j := p.2
  if j = 0 then full u else
  if j ≤ 2 then term u (decide (j = 2))
  else full (x.down u (decide (j = 4)))

def listId (p : Host) (a : ℕ) := (p.1*5+p.2)*32+a
def listCount (x : Frame) := x.a.size*5*32

def Place (x : Frame) (r : ℕ) (p : Host) :=
  Here x r p.1 ∧ p.2 < 5 ∧ Good x (cell x p) ∧ name x (cell x p) = r

def admissibleHost (y : Frame × Book × Host) :=
  let x := y.1
  let p := y.2.2
  let r := y.2.1.1
  let q := cell x p
  decide (0 < x.id p.1) && decide (owner x.a p.1 = r) &&
    decide (p.2 < 5) && admissible (x,q) && decide (name x q = r)

def hostFormula {F : Type} [Field F] [DecidableEq F] :
    Formula F admissibleHost := by fixed_formula [admitsFormula (F := F)]

variable {x : Frame} {R K b u v i j k l a r : ℕ} {t : Book} {p q : Host}

theorem host_iff : admissibleHost (x,t,p) = true ↔ Place x t.1 p := by
  simp only [admissibleHost,Bool.and_eq_true,decide_eq_true_eq,good_iff,and_assoc,
    Place,Here,Live,Frame.id,Nat.pos_iff_ne_zero]

theorem whole (x : Frame) (u : ℕ) : cell x (u,0) = full u := rfl

theorem terminal (x : Frame) (u : ℕ) (d : Bool) :
    cell x (u,d.toNat+1) = term u d := by cases d <;> rfl

theorem child (x : Frame) (u : ℕ) (d : Bool) :
    cell x (u,d.toNat+3) = full (x.down u d) := by cases d <;> rfl

theorem terminal_host (x : Frame) (p : Host) (tag : (cell x p).2.1 = 1) :
    (cell x p).1 = p.1 := by
  simp only [cell] at tag ⊢
  split_ifs at tag ⊢ <;> first | rfl | contradiction

theorem cell_inside (h : Route.Ready x R K) (p : Host) (good : Good x (cell x p))
    (hit : zone x (cell x p) i) : ownsAt x.s x.a p.1 i := by
  simp only [cell] at good hit
  split_ifs at good hit
  · exact (full_iff h).mp hit
  · exact (good.location h (.inl rfl) hit).1.owns
  have own := (full_iff h).mp hit
  have pos := h.tree.reg.positive (own.live h.tree.reg)
  exact (((h.tree.get pos).mp rfl).1.upper h.tree.toLinked).2.1.owns own

theorem Place.number (h : Place x r p) (lt : i < 32) :
    listId p i < listCount x := pack_lt (pack_lt h.1.1.bound h.2.1) lt

theorem listId_inj (hp : p.2 < 5) (hq : q.2 < 5) (hi : i < 32) (hj : j < 32)
    (eq : listId p i = listId q j) : p = q ∧ i = j := by
  unfold listId at eq
  rw [Prod.ext_iff]
  omega

theorem Place.complete (h : Place x r p) (s : Place x a q) (hi : i < 32) (hj : j < 32)
    (eq : listId p i = listId q j) : r = a ∧ p = q ∧ i = j := by
  obtain ⟨rfl,rfl⟩ := listId_inj h.2.1 s.2.1 hi hj eq
  exact ⟨h.1.2.symm.trans s.1.2,rfl,rfl⟩

theorem Here.whole (w : Here x r u) : Place x r (u,0) :=
  ⟨w,by change 0 < 5; decide,.full w.1,w.2⟩

theorem Here.term (w : Here x r u) (big : x.N < x.id u) (d : Bool) :
    Place x r (u,d.toNat+1) := by
  refine ⟨w,by cases d <;> simp,?_⟩
  rw [terminal]
  exact ⟨.term w.1 big,w.2⟩

theorem Here.down (w : Here x r u) (h : Route.Ready x R K) (d : Bool)
    (yes : ownsAt x.s x.a (x.down u d) i) : Place x r (u,d.toNat+3) := by
  have here := (w.child h (h.tree.reg.positive (yes.live h.tree.reg))).1
  refine ⟨w,by cases d <;> simp,?_⟩
  rw [Visit.child]
  exact ⟨.full here.1,here.2⟩

end GMP.Near.Visit
