import NR53.ReserveProbe
import NR53.ReserveAdjust
import NR53.UnionCost
import NR53.LinkMany

/-! The numerical minimum decides dormant activation and every subsequent parent comparison. The same cached reply works for every new group of this candidate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset

section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j r s t l h : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}

section
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}

def raw (p : Pane F) (q : Index) (a : ℕ) := ask p q (unit F a) a

def press (r : Reply) (t : ℕ) : Bool := !(decide (r.1.1 = 0)) && decide (r.1.1 < t)

def line (p : Pane F) (j : ℕ) (a : Fin n) := Front.read p.1 (parent p j) a.val

namespace Current
variable (c : Current R p L σ) (w : Covers D q L a (axis F a))
include c w

theorem wake_line (h : (raw p q a.val).1.1 ≠ 0) :
    First D L σ a (raw p q a.val).1.1 (line p (raw p q a.val).1.2) := by
  unfold raw at *
  obtain ⟨l,e⟩ := ask_first h
  obtain ⟨_,r,z⟩ := ask_hits.mp l
  exact ⟨by rw [← e]; exact c.notice_of r,by rwa [axis_value] at z,
    fun _ _ v d => (c.complete (denotes_unit _) w v (by rwa [axis_dot])).2⟩

theorem heard : Heard D L σ a ↔ (raw p q a.val).1.1 ≠ 0 := by
  constructor
  · rintro ⟨t,y,l,e⟩
    exact (c.complete (denotes_unit _) w l (by rwa [axis_dot])).1.ne'
  · intro h
    have e := c.wake_line w h
    exact ⟨_,_,e.issued,e.hit⟩

theorem pressure : press (raw p q a.val) (M (R.ofAxis a)).time = true ↔
    Pressure D R M L σ a := by
  simp only [press,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  constructor
  · rintro ⟨h,t⟩
    have z := c.wake_line w h
    exact ⟨_,_,z.issued,t,z.hit⟩
  · rintro ⟨t,y,h,l,u⟩
    have e := c.complete (denotes_unit _) w h (by rwa [axis_dot])
    exact ⟨e.1.ne',e.2.trans_lt l⟩

end Current

end

/-! Uniform scalar programs for testing a contact. All matrix and source reads are explicit, including the denominator of the correction. -/
section
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}

theorem fixed_stamp (p : Fixed F p₁) (j : Fixed F j₁) :
    Fixed F (fun x => stamp (p₁ x) (j₁ x)) := by
  have v := j.dec (.num 1)
  exact .by_test (j.eq (.num 0)) (.num 1) (.by_test (v.lt p.fst.fst.fst)
    ((p.snd.fst.get v).fst.branch (p.snd.snd.get v) (.num 0)) (.num 0))

theorem fixed_parent (p : Fixed F p₁) (j : Fixed F j₁) :
    Fixed F (fun x => parent (p₁ x) (j₁ x)) := by
  have v := j.dec (.num 1)
  exact ((Fixed.num 0).pair ((fixed_stamp p j).pair (.bit false))).pair
    (v.pair (p.snd.fst.get v).snd)

theorem fixed_value (p : Fixed F p₁) (y : Fixed F y₁) (j : Fixed F j₁) :
    Fixed F (fun x => value (p₁ x) (y₁ x) (j₁ x)) :=
  (read_cost p.fst (fixed_parent p j) y.fst).sub
    (y.snd.snd.mul (read_cost p.fst (fixed_parent p j) y.snd.fst))

theorem fixed_score (p : Fixed F p₁) (y : Fixed F y₁) (j : Fixed F j₁) :
    Fixed F (fun x => score (p₁ x) (y₁ x) (j₁ x)) :=
  .by_test (fixed_value p y j).isZero (.num 0) (fixed_stamp p j)

theorem fixed_adjust (p : Fixed F p₁) (i : Fixed F i₁) (j : Fixed F j₁) (k : Fixed F k₁) :
    Fixed F (fun x => adjust (p₁ x) (i₁ x) (j₁ x) (k₁ x)) :=
  i.pair (k.pair ((read_cost p.fst (fixed_parent p j) i).div
    (read_cost p.fst (fixed_parent p j) k)))

theorem fixed_record (a : Fixed F a₁) (j : Fixed F j₁) (t : Fixed F k₁) :
    Fixed F (fun x => record (a₁ x) (j₁ x) (k₁ x)) :=
  .by_test (t.eq (.num 0)) a ((Fixed.by_test (a.fst.fst.eq (.num 0)) (t.pair j)
    (.by_test (t.lt a.fst.fst) (t.pair j) a.fst)).pair (j.pushId a.snd))

/-! The time of the single program which supplies the list and minimum together is linear in the degree of the chosen name, including empty lists. -/
theorem fixed_unit (i : Fixed F i₁) :
    Fixed F (fun x => unit F (i₁ x)) :=
  i.pair (i.pair (.lit 0))

theorem paid_ask (p : Fixed F p₁) (q : Fixed F q₁) (y : Fixed F y₁) (i : Fixed F i₁)
    (e : Budget T) (l : ∀ k, (degree (q₁ (x k)) (i₁ (x k)+1) : ℝ) ≤ T k) :
    Paid F x (fun k => ask (p₁ (x k)) (q₁ (x k)) (y₁ (x k)) (i₁ (x k))) T := by
  have a := Fixed.var (X:=(X × ℕ) × Reply) (F:=F)
  have s := (q.get (i.inc (.num 1))).fst
  have j := (a.fst.fst.seq s).snd.get a.fst.snd
  have r := fixed_score (a.fst.fst.seq p) (a.fst.fst.seq y) j
  have b : Fixed F (fun _ : X => (((0,0),0,fun _ => 0) : Reply)) :=
    ((Fixed.num 0).pair (.num 0)).pair ((Fixed.num 0).pair (Fixed.num 0).empty)
  exact s.fst.payScan b (fixed_record a.snd j r) x e l

abbrev Request (F : Type) := Pane F × Index × Stick F × ℕ

/-! Each confirmed direction appends to the two-way index in constant charged time, with no scan of the earlier prefix. -/
section
variable {o₁ : X → Log F} {x₁ : X → Data F} {b₁ : X → Ids}

theorem fixed_startLog (x : Fixed F x₁) : Fixed F (fun i => startLog (x₁ i)) :=
  (x.pair (((Fixed.bit false).pair ((Fixed.num 0).pair (.lit 0))).empty.pair
    (Fixed.num 0).empty)).pair ((Fixed.num 0).empty.pair (.num 2))

theorem fixed_appendLog (x : Fixed F o₁) (y : Fixed F y₁) :
    Fixed F (fun i => appendLog (o₁ i) (y₁ i)) :=
  (x.fst.fst.pair ((x.fst.snd.fst.put y.fst ((Fixed.bit true).pair y.snd)).pair
    (x.fst.snd.snd.put y.fst x.snd.snd))).pair
      ((x.snd.fst.put x.snd.snd (y.fst.inc (.num 1))).pair (x.snd.snd.inc (.num 1)))

theorem fixed_press (r : Fixed F a₁) (t : Fixed F k₁) :
    Fixed F (fun i => press (a₁ i) (k₁ i)) :=
  (r.fst.fst.eq (.num 0)).neg.both (r.fst.fst.lt t)

theorem fixed_parent_id (x : Fixed F o₁) (t : Fixed F k₁) :
    Fixed F (fun i => (o₁ i).2.1 (k₁ i)) :=
  x.snd.fst.get t

end

end

end

/-! A sparse directory for a single stop. Initially every original part is its own component. The header is stored only at the retained part name, independently of the balancing root. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l h : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}

abbrev Header := ℕ × ℕ × Bool
abbrev Dir := Union.Links × Mem Header

def addr (R : Hubs D H) (g : H) := (R.hub g).val
def clear : Dir := (Union.empty,fun _ => (0,0,false))
def title (w : Cell F (Fin n)) : Header := (w.pin.val,w.time,if w.wide then true else false)
def atKey (r : Dir) (j : ℕ) : Header :=
  if (r.2 j).2.1 = 0 then (j,0,false) else r.2 j

def keyAt (x : Data F) (r : Dir) (k i : ℕ) := Union.find r.1 k (x.2.1 i)
def header (x : Data F) (r : Dir) (k i : ℕ) := atKey r (keyAt x r k i)

structure Tracks (R : Hubs D H) (r : Dir) (M : Table F H (Fin n)) (k : ℕ) : Prop where
  height : logFactor (Fintype.card H) ≤ k
  tree : Union.Represents (addr R) (R.leader M) r.1
  cells : ∀ g, atKey r (addr R (R.leader M g)) = title (M g)

variable {r₀ : Dir} {x₀ : Data F}

theorem addr_inj (R : Hubs D H) : Function.Injective (addr R) :=
  fun i j h => (R.own i).symm.trans ((congrArg R.ofAxis (Fin.ext h)).trans (R.own j))

theorem tracks_clear (R : Hubs D H) (e : logFactor (Fintype.card H) ≤ k) :
    Tracks R clear R.blank k := by
  have u : R.leader R.blank = id := funext R.own
  refine ⟨e,by rw [u];exact Union.singletons (addr_inj R),?_⟩
  intro g;rw [u];simp [atKey,clear,title,Hubs.blank,addr]

namespace Tracks
variable (r : Tracks R r₀ M k)
include r

theorem name (h : InputOK R x₀) (a : Fin n) :
    keyAt x₀ r₀ k a.val = addr R (R.leader M (R.ofAxis a)) := by
  rw [keyAt,h.hub]
  exact r.tree.get r.height _

theorem get (h : InputOK R x₀) (a : Fin n) :
    header x₀ r₀ k a.val = title (M (R.ofAxis a)) := by
  rw [header,r.name h,r.cells]

end Tracks

end

end NR53.Reserve
