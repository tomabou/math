import NR53.RulesCost
import NR53.Flow
import NR53.Magnitude

/-! The cap, the trial tree, and their computation from scalar tables. -/
set_option autoImplicit false
namespace NR53.Forest
open Finset Phase Locations Graph

section
variable {m : ℕ} {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {w : Mem Bool}

def upper (m p : ℕ) (a : Mem ℤ) (t : TreeData) :=
  1 + totalN p (fun j => (a j).natAbs) + totalN m (fun j => (t.2.1 j).natAbs)
    + totalN t.1 t.2.2.2

def bounds (g : Graph) (t : TreeData) (M : ℕ) (s : Mem Bool) :=
  tab 0 g.1 (fun k => leastTime (if s k then M else 0) t.1
    (fun j => if g.2.2.1 k j then t.2.2.2 j else M))

def testBounds (m : ℕ) (t : TreeData) (M : ℕ) (w : Mem Bool) :=
  bounds (graph m t) t M (rules (graph m t) m t.1 w).2

namespace ForSet
variable (d : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
include d v

theorem test_le (M : ℕ) (k : Fin (count t+1)) (b : ℕ) :
    b ≤ testBounds m t M w k.val ↔
      b ≤ M ∧ (k ∉ G.pick S → b = 0) ∧ ∀ i ∈ G.star k, b ≤ (readTree m t).len i := by
  rw [testBounds,bounds,Describes.graph_size,tab_in _ _ k.isLt,least_iff]
  simp only [d.pick_eq v]
  constructor
  · rintro ⟨a,c⟩
    refine ⟨by split at a <;> omega,fun h => by simp [h] at a; exact a,?_⟩
    intro i hi
    have e := c i.val i.isLt
    change b ≤ (if incident m t k.val i.val then _ else _) at e
    rw [ite_eq_left ((d.branch k i).mpr hi)] at e
    exact e
  · rintro ⟨a,c,l⟩
    refine ⟨by split <;> first | exact a | rw [c (by assumption)],?_⟩
    intro i hi
    split
    next h => exact l ⟨i,hi⟩ ((d.branch k ⟨i,hi⟩).mp h)
    next => exact a

theorem capped (M : ℕ) :
    G.Caps (readTree m t) S M (fun k => testBounds m t M w k.val) := by
  have h (k : Fin (count t+1)) := (d.test_le v M k _).mp le_rfl
  exact ⟨fun k => (h k).1, fun k => (h k).2.2, fun k => (h k).2.1,
    fun k a b c l => (d.test_le v M k b).mpr ⟨c,fun z => absurd a z,l⟩⟩

omit v in
theorem motion (u : Mem ℕ) :
    readTree m (shift m t (graph m t) u) =
      G.move (readTree m t) (fun k => u k.val) := by
  dsimp only [readTree,shift,move]
  congr 1
  · funext x
    rw [tab_in _ _ x.isLt,d.seat]; rfl
  · funext i
    rw [tab_in _ _ i.isLt,drops,tab_in _ _ i.isLt]
    simp only [graph,totalN,drop,toll,d.branch]
    rfl

end ForSet

end

/-! Evaluation of the finite cap and preparation of the trial tree. -/
section
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {m p n e M : I → ℕ} {g : I → Graph} {t : I → TreeData}
  {w : I → Mem Bool} {a : I → Mem ℤ} {T : I → ℝ}

abbrev Request := (ℕ × ℕ) × Mem ℤ × TreeData × Mem Bool
abbrev Plan := (ℕ × Bool) × Graph × Mem Bool × Mem ℕ × TreeData

def request (m p : ℕ) (a : Mem ℤ) (t : TreeData) (w : Mem Bool) : Request :=
  ((m,p),a,t,w)

def plan (x : Request) : Plan :=
  let m := x.1.1
  let t := x.2.2.1
  let M := upper m x.1.2 x.2.1 t
  let g := graph m t
  let s := rules g m t.1 x.2.2.2
  let b := bounds g t M s.2
  ((M,s.1),g,s.2,b,shift m t g b)

theorem fixed_size {X : Type} {z : X → ℤ} (h : Fixed F z) :
    Fixed F (fun x => (z x).natAbs) :=
  h.absInt.clip.congr (by intro x; omega)

theorem paid_upper (h : Budget T) (mx : ∀ i, (m i:ℝ) ≤ T i)
    (px : ∀ i, (p i:ℝ) ≤ T i) (ex : ∀ i, ((t i).1:ℝ) ≤ T i) :
    Paid F (fun i => request (m i) (p i) (a i) (t i) (w i))
      (fun i => upper (m i) (p i) (a i) (t i)) T := by
  let z := fun i => request (m i) (p i) (a i) (t i) (w i)
  have u := Fixed.var (F := F) (X := Request)
  have x := Fixed.var (F := F) (X := Request × ℕ)
  have d := x.fst.snd.snd.fst
  have y := u.fst.snd.sumN (fixed_size (x.fst.snd.fst.get x.snd)) z h px
  have q := u.fst.fst.sumN (fixed_size (d.snd.fst.get x.snd)) z h mx
  have s := u.snd.snd.fst.fst.sumN (d.snd.snd.snd.get x.snd) z h ex
  have b := Fixed.var (F := F) (X := ℕ × ℕ × ℕ)
  exact (y.pair (q.pair s)).thenFixed
    ((((Fixed.num 1).inc b.fst).inc b.snd.fst).inc b.snd.snd) h

theorem paid_bounds (q : Square n T) (v : ∀ i, (g i).1 < n i)
    (ex : ∀ i, (t i).1 < n i) :
    Paid F (fun i => (g i,t i,M i,w i)) (fun i => bounds (g i) (t i) (M i) (w i)) T := by
  let A := Graph × TreeData × ℕ × Mem Bool
  have u := Fixed.var (F := F) (X := A)
  have x := Fixed.var (F := F) (X := A × ℕ)
  have z := Fixed.var (F := F) (X := (A × ℕ) × ℕ)
  have b := (x.fst.snd.snd.snd.get x.snd).branch x.fst.snd.snd.fst (.num 0)
  have y := z.fst.fst
  have f := ((y.fst.snd.snd.fst.get z.fst.snd).get z.snd).branch
    (y.snd.fst.snd.snd.snd.get z.snd) y.snd.snd.fst
  exact u.fst.fst.minTable u.snd.fst.fst b f _ q.budget
    (fun i => q.rect i (v i).le (ex i))

theorem paid_plan (q : Square n T) (mx : ∀ i, m i < n i)
    (px : ∀ i, (p i:ℝ) ≤ T i) (ex : ∀ i, (t i).1+1 < n i) :
    let z := fun i => request (m i) (p i) (a i) (t i) (w i)
    Paid F z (fun i => plan (z i)) T := by
  let z := fun i => request (m i) (p i) (a i) (t i) (w i)
  have h := q.budget
  have u := Paid.input (a := z) (F := F) (T := T)
  have y := u.snd.snd.fst
  have c := paid_upper (F := F) (a := a) (w := w) h (fun i => q.line i (mx i).le)
    px (t := t) (fun i => q.line i (by have := ex i; omega))
  have g := (u.fst.fst.pair y).seq (paid_graph q mx ex)
  have l (i) : (t i).1 < n i := by have := ex i; omega
  have v (i) : (graph (m i) (t i)).1 < n i := by
    rw [Describes.graph_size]; have := count_le (t i); have := ex i; omega
  have s := (g.pair (u.fst.fst.pair (y.fst.pair u.snd.snd.snd))).seq (paid_rules q v mx l)
  have b := (g.pair (y.pair (c.pair s.snd))).seq (paid_bounds q v l)
  have f := (u.fst.fst.pair (y.pair (g.pair b))).seq (paid_shift q (fun i => (mx i).le)
    v (fun i => (l i).le))
  exact (c.pair s.fst).pair (g.pair (s.snd.pair (b.pair f)))

end

end NR53.Forest
