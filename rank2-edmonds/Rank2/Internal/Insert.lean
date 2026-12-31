import Rank2.Internal.Sweep

/-! Recovering each absolute displacement by a single indexed write.
The answer height uses the actual alphabet entries and the number of
successful steps, independently of the larger working height. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge.Scene
open Surface Transfer Pencil Frag
open Forest (Tree)
open Code Run

abbrev ShiftIn (m : ℕ) := Both (SiteIndex m) (Both Scalar (Point m))

variable {m n d h c w : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {M : Surface m K} {T : Tree (Support.all m)}
    {z : Fin d → K} {x : K} {r i j : Fin m} {v : Fin 3 → K}
    {A : Wire} {y : A K} {a : Fin m → K}

def prepend (m : ℕ) : Code (ShiftIn m) (Point m) :=
  .write (.seq .snd .snd) .fst (.add (.seq .snd .fst) (.read (.seq .snd .snd) .fst))

omit [Field K] [DecidableEq K] in
theorem prepend_point [Field K] (r : Fin m) (x : K) (a : Fin m → K) :
    spike r x + a = Function.update a r (x+a r) := by
  funext i
  by_cases he : i = r <;> simp [spike_apply,he]

theorem prepend_low (hx : height g x ≤ c) (ha : Stage.Bounded g h a) (r : Fin m) :
    Stage.Bounded g (c+h+3) (spike r x+a) := by
  rw [prepend_point]
  exact Twin.Holds.bounded_update (fun p => (ha p).trans (by omega)) (height_op .add hx (ha r)) _

theorem prepend_ok (hx : height g x ≤ c) (ha : Stage.Bounded g h a) (r : Fin m) :
    Cost g (prepend m) (r,x,a) (spike r x+a) 3 (c+h+3) := by
  have hh := prepend_low hx ha r
  rw [prepend_point] at hh ⊢
  let Y : ShiftIn m K := (r,x,a)
  have hp := (Peek.fst (A := SiteIndex m) (B := Both Scalar (Point m))
    g r (x,a)).cost (h := 0) trivial
  have ht := Peek.snd (A := SiteIndex m) (B := Both Scalar (Point m)) g r (x,a)
  have hx' := ht.left.cost (h := c) hx
  have ha' := ht.right.cost (h := h) ha
  have hu := (hx'.add (ha'.read hp)).run
  rw [Nat.max_zero] at hu
  refine ⟨?_,hh⟩
  let Q : Code (ShiftIn m) Scalar := .add (.seq .snd .fst) (.read (.seq .snd .snd) .fst)
  change Meets ((Code.write (.seq .snd .snd) .fst Q).run (height g) Y)
    (Function.update a r (x+a r)) 3 (c+h+3)
  have hq : Meets (Q.run (height g) Y) (x + a r) 2 (c+h+3) := hu
  rw [Code.run]
  simp only [Meets,bind_val,bind_work,bind_peak,hq.1,Code.run,Run.step,Y,
    Run.pure,Nat.zero_add,Nat.zero_max,Nat.max_zero]
  exact ⟨trivial,Nat.add_le_add_right hq.2.1 _,hq.2.2⟩

def span (n c : ℕ) := n*(c+3)+2

def Done (g : Gauge K) (c n : ℕ) (T : Tree (Support.all m)) (M : Surface m K)
    (P : Code A (Point m)) (y : A K) (w h : ℕ) :=
  ∃ a, Cost g P y a w h ∧ Stage.Bounded g (span n c) a ∧ Answer T M.mid M.rhs a

theorem Done.weaken {P : Code A (Point m)} {W H : ℕ}
    (hd : Done g c n T M P y w h) (hw : w ≤ W) (hh : h ≤ H) :
    Done g c n T M P y W H := by
  obtain ⟨a,ha,hb,he⟩ := hd
  exact ⟨a,ha.weaken hw hh,hb,he⟩

def zero (m : ℕ) : Code A (Point m) := .tab fun _ => .lit false

theorem zero_ok (g : Gauge K) (c : ℕ) (y : A K)
    (ht : Tracks T M r i j v n) (he : ¬ Hint T M r i j) :
    Done g c n T M (zero m) y (m*3) 2 := by
  obtain ⟨u,hu,_⟩ := ht
  have h₀ := Cost.table (p := fun _ : Fin m => (Code.lit false : Code A _))
    (v := (0 : Fin m → K)) (fun _ => Cost.lit g y false)
  rw [Fintype.card_fin] at h₀
  exact ⟨_,h₀,fun i => Nat.le_trans (h₀.low i) (by unfold span; omega),hu.done_at_zero he⟩

end Rank2.Internal.Bridge.Scene
