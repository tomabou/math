import Rank2.Internal.PeelTotals
import Rank2.Internal.Counters

/-! Single-cell updates of the count and sum tables. All quantities in
this calculation are integer indices or Boolean flags. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Peel.Machine
open Rank2.Internal

abbrev Vertex (n : ℕ) := Addr (Fin n)
abbrev Arrows (n : ℕ) := Table (Fin n) (Vertex n)
abbrev Network (n : ℕ) := Both (Arrows n) (Arrows n)
abbrev Score (n : ℕ) := Table (Fin n) (Both Index Index)

variable {n : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
  {A : Wire} {x : A K} {u v w k : ℕ} {i j r : Fin n} {G : Graph n}
  {a : Totals n} {I J R : Code A (Vertex n)} {T : Code A (Score n)}
  {B : Code A (Network n)} {p : Code A Index}

def network (G : Graph n) : Network n K := (G.left,G.right)

omit [DecidableEq K] in
theorem net_low (g : Gauge K) (G : Graph n) : Low g 0 (Network n) (network G) :=
  ⟨fun _ => trivial,fun _ => trivial⟩

omit [DecidableEq K] in
theorem scores_low (g : Gauge K) (a : Totals n) : Low g 0 (Score n) a :=
  fun _ => ⟨trivial,trivial⟩

theorem bounded (h : Cost g p x k w 0) (o : Fin n) :
    Cost g (.bounded p o) x (State.addr o k) (w+2) 0 := by
  refine ⟨?_,trivial⟩
  simp only [Code.run,Run.Meets,Run.bind_val,Run.bind_work,Run.bind_peak,h.run.1,
    Run.step,Nat.max_zero,State.addr]
  exact ⟨trivial,Nat.add_le_add_right h.run.2.1 _,h.run.2.2⟩

def same (I J : Code A (Vertex n)) :=
  Frag.both (.le (.toNat I) (.toNat J)) (.le (.toNat J) (.toNat I))

theorem same_ok (hi : Cost g I x i u 0) (hj : Cost g J x j v 0) :
    Tests g (same I J) x (i = j) (2*(u+v)+8) 0 := by
  have he := (hi.index.le hj.index).both (hj.index.le hi.index)
  rw [← le_antisymm_iff,← Fin.ext_iff] at he
  exact he.weaken (by omega) le_rfl

def revise (up : Bool) (T : Code A (Score n)) (R I : Code A (Vertex n)) :=
  let t := T.read I
  let op := if up then @Code.plus A else @Code.minus A
  T.write I (.pair (op (t.seq .fst) (.number 1)) (op (t.seq .snd) (.toNat R)))

theorem revise_ok (up : Bool) (ht : Cost g T x a w 0) (hr : Cost g R x r v 0)
    (hi : Cost g I x i u 0) :
    Cost g (revise up T R I) x (modify up r i a) (3*w+3*u+v+7) 0 := by
  have h := ht.read hi
  have h₁ := Cost.number (A := A) g x 1
  cases up
  · exact (ht.set hi ((h.left.minus h₁).pair (h.right.minus hr.index))).weaken
      (by omega) le_rfl
  exact (ht.set hi ((h.left.plus h₁).pair (h.right.plus hr.index))).weaken
    (by omega) le_rfl

def changeRow (up : Bool) (B : Code A (Network n)) (R : Code A (Vertex n))
    (T : Code A (Score n)) :=
  let a := (B.seq .fst).read R
  let b := (B.seq .snd).read R
  let first := revise up T R a
  Code.cond (same a b) first (revise up first R b)

theorem changeRow_ok (up : Bool) (hb : Cost g B x (network G) u 0)
    (hr : Cost g R x r v 0) (ht : Cost g T x a w 0) :
    Cost g (changeRow up B R T) x (both G up r a) (16*u+20*v+9*w+53) 0 := by
  have ha := hb.left.read hr
  have hc := hb.right.read hr
  have hj := same_ok ha hc
  have h₁ := revise_ok up ht hr ha
  have h₂ := revise_ok up h₁ hr hc
  unfold changeRow both
  apply Cost.weaken (w := 2*(u+(v+1)+(u+(v+1)))+8+1+(12*u+16*v+9*w+40))
    (h := 0) _ (by omega) le_rfl
  by_cases he : G.left r = G.right r
  · rw [ite_eq_left he]
    exact (hj.pos he h₁).weaken (by omega) le_rfl
  rw [ite_eq_right he]
  exact (hj.neg he h₂).weaken (by omega) le_rfl

end Rank2.Peel.Machine
