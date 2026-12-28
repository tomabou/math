import GMP.Time.Search.Reads

/-!
# Testing a candidate pair

Labels and block names are read only through the scalar tables.
The two-unit contact test is required to agree with the reference
matrix only when the positions belong to distinct current blocks.
-/

namespace GMP.Search.Change.Core

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

abbrev Predicate := Core × ℕ × ℕ → Run Bool

def two (f : Predicate) (z : Core × ℕ × ℕ) : Run Bool :=
  branch (Cost.eq z.2.1 0) (fun _ => ret false) (fun _ =>
  branch (Cost.eq z.2.2 0) (fun _ => ret false) (fun _ => f z))

def free (s : Core × ℕ × ℕ) : Run Bool :=
  Cost.bind (unseen (s.1,s.2.2)) fun r =>
  Cost.bind (adjacent s) (Cost.conj r)

def crossing (s : Core × ℕ × ℕ) : Run Bool :=
  Cost.bind (disjoint s) fun r =>
  Cost.bind (adjacent s) (Cost.conj r)

theorem two_checked {f : Predicate} (h : Expr Bit f) :
    Expr Bit (two f) := by certify_cost [h]

theorem free_checked : Expr Bit free := by certify_cost [unseen_checked,adjacent_checked]

theorem crossing_checked : Expr Bit crossing := by
  certify_cost [disjoint_checked,adjacent_checked]

theorem two_cost (f : Predicate) (q : Core) (x y : ℕ) :
    (two f (q,x,y)).2 ≤ 4 + (f (q,x,y)).2 := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [two,branch,Cost.eq,hx,hy,ret] <;> omega

theorem free_cost (q : Core) (x y : ℕ) : (free (q,x,y)).2 ≤ 178 := by
  have := adjacent_cost q x y
  simp only [free,Cost.bind,Cost.conj,unseen,Cost.read,Cost.neg,Cost.eq]
  omega

theorem crossing_cost (q : Core) (x y : ℕ) : (crossing (q,x,y)).2 ≤ 188 := by
  have := adjacent_cost q x y
  simp only [crossing,disjoint,Cost.bind,Guide.look_eq,Cost.eq,Cost.neg,Cost.conj]
  omega

variable {n m k h i j : ℕ} {x y : Node n m} {t : State (Node n m) Bit}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {fn : Node n m → Physical.Code (Node n m)} {q : Core}

theorem two_val (f : Predicate) (q : Core) (a b : Option (Node n m)) :
    (two f (q,(a.map num).getD 0,(b.map num).getD 0)).1 = true ↔
      ∃ x y, a = some x ∧ b = some y ∧ (f (q,num x,num y)).1 = true := by
  have nz (x : Node n m) : num x ≠ 0 := ne_of_gt (Names.positive x)
  cases a <;> cases b <;> simp [two,branch,Cost.eq,nz,ret]

namespace Ready

variable (a : q.Ready G s t fn)
include a

theorem core : (config G.matrix s).Core t :=
  a.directory.ok.1.1.core a.directory.ok.2.2.1 a.directory.ok.1.2.1

theorem virgin (xread : t.vl.read k i = some x)
    (yread : (config G.matrix s).input[j]? = some y)
    (fresh : (machine G.matrix s).unseen t y = true) :
    t.block x ≠ t.block y ∧ t.block x ≠ t.block ((config G.matrix s).mate y) := by
  obtain ⟨line,_⟩ := a.core.virgin yread fresh
  have labeled : t.labeled x = true := (a.core.ord.slots k i x xread).1
  obtain ⟨ny,nm⟩ := line.away (.inl labeled)
  exact ⟨fun e => ny (a.core.single _ (line.fresh _ (.inl rfl)).1 _ e),
    fun e => nm (a.core.single _ (line.fresh _ (.inr rfl)).1 _ e)⟩

theorem free_val (hs : UMP.Independent G.matrix s)
    (xread : t.vl.read k i = some x) (yread : (config G.matrix s).input[j]? = some y) :
    (free (q,num x,num y)).1 = true ↔
      (machine G.matrix s).unseen t y = true ∧ (machine G.matrix s).edge t x y = true := by
  simp only [free,Cost.bind,Cost.conj,Bool.and_eq_true,a.unseen_val]
  exact and_congr_right fun fresh => by rw [a.adjacent_val hs (a.virgin xread yread fresh).1]; rfl

theorem crossing_val (hs : UMP.Independent G.matrix s) (x y : Node n m) :
    (crossing (q,num x,num y)).1 = true ↔
      (machine G.matrix s).edge t x y = true ∧ (machine G.matrix s).separate t x y = true := by
  have sep : (machine G.matrix s).separate t x y = true ↔ t.block x ≠ t.block y := by
    simp [machine,Config.model,Config.interface]
  simp only [crossing,Cost.bind,Cost.conj,Bool.and_eq_true,a.disjoint_val,sep]
  rw [and_comm (a := (machine G.matrix s).edge t x y = true)]
  exact and_congr_right fun h => by rw [a.adjacent_val hs h]; rfl

end Ready
end GMP.Search.Change.Core
