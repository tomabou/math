import NR53.ViewCost

/-! Specification indices for a single invocation. No component of
the ghost state is given to the program by the caller. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary

section
open Cursor
variable {F : Type} [Field F] [DecidableEq F]

structure Sample (F : Type) [Field F] [DecidableEq F] where
  p : ℕ
  r : ℕ
  N : ℕ
  J : Selection p
  S : Selection r
  M : Three.Data J S F
  cap : 2*p ≤ N
  sz : 2*J.card+S.card = r
  s : Arena F p r N
  ok : workset M N s
  desk : Desk (Frame F)
  cur : (task F J S N).current s desk

namespace Sample
variable (a : Sample F)
abbrev u := a.desk.2.2.2.2
abbrev c := cfg a.J a.S a.N
abbrev view := task F a.J a.S a.N
abbrev V := Vertex a.p a.r (a.N+1)
abbrev State := Arena F a.p a.r a.N
abbrev Out := Result a.State a.V
abbrev top := header (a.c.model (F := F)) a.r (a.r/2)
theorem showing : Displays a.J a.S a.N a.s a.u := a.cur.2.2
def bill (z : a.Out) : ℝ := 8 * (a.view.cost a.s z.state 1 : ℝ)
def Yields (z : a.Out) (w : Desk (Frame F)) :=
  a.view.Represents z w ∧ a.view.After a.s z.state

theorem ample (z : a.Out) : 8*(limit a.u:ℝ) ≤ a.bill z := by
  have h : limit a.u = a.view.rate := a.showing.book.levels
  rw [h]
  unfold bill
  gcongr
  simp [Task.cost]
theorem levels : 1 ≤ limit a.u := by
  rw [show limit a.u = depth a.p a.r a.N from a.showing.book.levels]
  exact logFactor_pos _
theorem covers (z : a.Out) : 1 ≤ a.bill z := by
  exact le_trans (by have h : (1:ℝ) ≤ limit a.u := by exact_mod_cast a.levels
                     linarith) (a.ample z)
theorem idle : a.Yields (.done a.s) (wrap a.u) :=
  ⟨wrap_current a.showing,a.view.same _⟩
end Sample

structure GCase (F : Type) [Field F] [DecidableEq F] extends Sample F where
  k : ℕ
  i : ℕ
  j : ℕ
  row : i < ((cfg J S N).model (F := F)).width
  col : j < ((cfg J S N).model (F := F)).inputs
  growing : (cfg J S N).model.Growing (workset M N) k i j s

structure ICase (F : Type) [Field F] [DecidableEq F] extends Sample F where
  k : ℕ
  a : ℕ
  i : ℕ
  j : ℕ
  round : k < r/2
  upper : a < k+1
  row : i < ((cfg J S N).model (F := F)).width
  col : j < ((cfg J S N).model (F := F)).width
  inspecting : (cfg J S N).model.Inspecting (workset M N) k (k+1+a) i j s

end

/-! The slot range checks and the two possible orientations of an
edge are scalar tests. An unread slot never licenses an update. -/
section
variable {r p N j k : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {s t : Arena F p r N} {x y z : Vertex p r (N+1)}
  {f : UMP.HI.Fork (Vertex p r (N+1))}
variable {u : Frame F} {g : Guidebook} {d : Step2 (Vertex p r (N+1))}
  {l i : ℕ} {b : ForestData} {v : Vertex p r (N+1)}
open Cursor

def adjacent (u : Frame F) (i j : ℕ) :=
  (!decide ((chart u).2.1 i j = 0)) || (!decide ((chart u).2.1 j i = 0))

theorem fixed_adjacent {X : Type} {u : X → Frame F} {x y : X → ℕ}
    (w : Fixed F u) (a : Fixed F x) (b : Fixed F y) :
    Fixed F (fun i => adjacent (u i) (x i) (y i)) := by
  have h := w.snd.snd.fst.snd.fst
  exact ((h.get a |>.get b).isZero.neg).either ((h.get b |>.get a).isZero.neg)

theorem Displays.edge (q : Displays J S N s u) (x y : Vertex p r (N+1)) :
    adjacent u (ident x) (ident y) = (cfg J S N).model.edge s x y := by
  change _ = UMP.HI.edge s.A x y
  unfold adjacent UMP.HI.edge
  rw [q.numeric x y,q.numeric y x]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem Displays.slot (q : Displays J S N s u) (e : (cfg J S N).model.vl s k i = some x) :
    i < ((shelves u).1 k).1 ∧ ((shelves u).1 k).2 i = ident x := by
  rw [Contains.arrays q.slots]
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp (show (s.vl.bucket k)[i]? = some x from e)
  exact ⟨hi,(Tape.at_id _ _ _ hi).trans (congrArg ident eq)⟩

theorem Displays.occupied (q : Displays J S N s u) (e : i < ((shelves u).1 k).1) :
    ∃ x, (cfg J S N).model.vl s k i = some x := by
  rw [Contains.arrays q.slots] at e
  exact ⟨_,List.getElem?_eq_getElem (show i < (s.vl.bucket k).length from e)⟩

theorem Displays.input (q : Displays J S N s u)
    (e : ((cfg J S N).model (F := F)).input j = some y) :
    j < u.1.2.2.2.1 ∧ u.1.2.2.2.2 j = ident y := by
  rw [q.book.names]
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp (show (cfg J S N).input[j]? = some y from e)
  exact ⟨hi,(Tape.at_id _ _ _ hi).trans (congrArg ident eq)⟩

omit [DecidableEq F] in
theorem size_line (b : Bool) :
    s.vl.size ≤ ((cfg J S N).discover s k x y b).vl.size := by
  intro l
  cases b <;> exact VL.mono

omit [DecidableEq F] in
theorem size_fork : s.vl.size ≤ ((cfg J S N).merge s k x y).vl.size := by
  intro l
  unfold UMP.HI.Config.merge
  split
  · exact le_rfl
  split
  · split
    · exact le_rfl
    · exact VL.mono
  · exact VL.mono

end

/-! Time available for a live cell. Only a new basic node permits
the long orientation of the pivot. -/
section
open Cursor
variable {F : Type} [Field F] [DecidableEq F]
namespace Sample
variable {a : Sample F} {z : a.Out} {l : ℕ} {b : Bool}

theorem credit (p : Pays a.c a.s z.state l b) :
    8*charge a.r (span a.p a.r a.N) l b*limit a.u ≤
      8*a.view.cost a.s z.state 1 := by
  rw [mul_assoc,mul_comm _ (limit a.u)]
  rw [show limit a.u = depth a.p a.r a.N from a.showing.book.levels]
  exact Nat.mul_le_mul_left _ (step_bound p).2

theorem scan_fee (p : Pays a.c a.s z.state l b) (x : a.V)
    (pos : 1 ≤ l) (flip : a.c.base x = false → b = true) :
    ((scans a.u (ident x):ℝ)+1)*limit a.u ≤ a.bill z := by
  unfold bill
  suffices scans a.u (ident x)+1 ≤ 8*charge a.r (span a.p a.r a.N) l b by
    exact_mod_cast (Nat.mul_le_mul_right _ this).trans (credit p)
  have le := Nat.mul_le_mul_left (a.r+1) pos
  unfold scans charge
  rw [a.showing.book.side]
  cases e : a.c.base x
  · rw [flip e]
    simp only [Bool.false_eq_true,ite_false,ite_true,a.showing.book.width]
    omega
  · have h := a.showing.lane_bound a.cap a.sz a.ok
    simp only [ite_true]
    omega

theorem link_fee (p : Pays a.c a.s z.state l b) :
    ((l:ℝ)+2)*limit a.u ≤ a.bill z := by
  have low := Nat.mul_le_mul_right l (show 1 ≤ a.r+1 by omega)
  have le : l+2 ≤ 8*charge a.r (span a.p a.r a.N) l b := by unfold charge;omega
  unfold bill
  exact_mod_cast (Nat.mul_le_mul_right _ le).trans (credit p)

theorem climb_fee (p : Pays a.c a.s z.state l b) :
    ((l:ℝ)+1)*((limit a.u:ℝ)+1) ≤ a.bill z := by
  have low := Nat.mul_le_mul_right l (show 1 ≤ a.r+1 by omega)
  have le : (l+1)*2 ≤ 8*charge a.r (span a.p a.r a.N) l b := by unfold charge;omega
  have lim := a.levels
  have h : (l+1)*(limit a.u+1) ≤ 8*a.view.cost a.s z.state 1 := by
    apply le_trans _ (credit p)
    apply le_trans _ (Nat.mul_le_mul_right _ le)
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    omega
  unfold bill
  exact_mod_cast h

theorem sort_fee (p : Pays a.c a.s z.state l b) :
    (l:ℝ)*(4*a.r+2) ≤ a.bill z := by
  have le : l*(4*a.r+2) ≤ 8*charge a.r (span a.p a.r a.N) l b := by
    unfold charge
    rw [mul_comm l,add_mul,mul_assoc,show (a.r+1)*l = a.r*l+l by ring]
    omega
  unfold bill
  have h := Nat.mul_le_mul_left (8*charge a.r (span a.p a.r a.N) l b) a.levels
  rw [mul_one] at h
  exact_mod_cast le.trans (h.trans (credit p))

end Sample
end

end NR53.Ordinary.HI
