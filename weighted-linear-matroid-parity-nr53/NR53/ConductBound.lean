import NR53.CursorPanel
import UMP.HIRoundScan
import UMP.HIRoundPairs

/-! Concrete nested scans driven by two scalar actions. The upper
bucket numbered a in round k has high level k+1+a. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Cursor
open Finset UMP.HI
variable {F X Y S V : Type} [Field F] [DecidableEq F]
variable {Z : Type} {m : Model S V} {D : Task S V (Buffer Z)}
variable {s t : S} {r k n h i j : ℕ} {P : S → Prop}

section

abbrev Round := Header × ℕ
abbrev Row := Round × ℕ
abbrev Band := Row × ℕ

structure Cells (F Z : Type) where
  grow : Part F Band (Buffer Z)
  inspect : Part F (Band × ℕ) (Buffer Z)

structure Valid (D : Task S V (Buffer Z)) (m : Model S V) (P : S → Prop) (r : ℕ)
    : Prop extends Visible D where
  law : m.Law P
  vacant : ∀ s l i, D.sizes s l ≤ i → m.vl s l i = none
  ordered : ∀ s k i j, P s → m.Free s k i j → j < m.inputs → j < frontSize m.inputs r k

structure Controls (b : Cells F Z) (D : Task S V (Buffer Z)) (m : Model S V)
    (P : S → Prop) (r n : ℕ) : Prop extends Valid D m P r where
  grow : ∀ s k i j, k < n → i < m.width → j < m.inputs →
    m.Growing P k i j s →
    D.Runs b.grow (((header m r n,k),i),j) s (m.growOne k i j s) (fun _ => 1)
  inspect : ∀ s k a i j, k < n → a < k+1 → i < m.width → j < m.width →
    m.Inspecting P k (k+1+a) i j s →
    D.Runs b.inspect ((((header m r n,k),a),i),j) s
      (m.inspectOne k (k+1+a) i j s) (fun _ => 1)

theorem fixed_front : Fixed F (fun x : Row × Buffer Z =>
    frontSize x.1.1.1.2.1 x.1.1.1.2.2.1 x.1.1.2) := by
  have v := (Fixed.var (F := F) (X := Row × Buffer Z)).fst.fst
  exact Fixed.by_test ((v.snd.rem (.num 2)).eq (.num 0)) v.fst.snd.fst v.fst.snd.snd.fst

theorem fixed_high : Fixed F (fun x : Row => x.1.2+1+x.2) :=
  (Fixed.left.snd.inc (.num 1)).inc Fixed.right

theorem fixed_low : Fixed F (fun x : Band => 2*x.1.1.2+1-(x.1.1.2+1+x.1.2)) :=
  (((Fixed.num 2).times Fixed.left.fst.snd).inc (.num 1)).dec (Fixed.left.seq fixed_high)

def bySize {u : X → ℕ} (h : Fixed F u) : Quick F (Point X (Buffer Z)) Bool :=
  stopAt ((Fixed.right.snd.fst.get (Fixed.left.seq h)).fst)

def byFuel {d : X → ℕ} (h : Fixed F d) : Quick F (Point X (Buffer Z)) Bool :=
  stopAt (Fixed.left.seq h)

namespace Cells
variable (b : Cells F Z)

def growRow := b.grow.loop (stopAt fixed_front) (constCode Fixed.left.fst.snd.fst)
def lower := b.growRow.loop (bySize Fixed.right) (constCode Fixed.left.fst)
def checkRow := b.inspect.loop (bySize fixed_low) (constCode Fixed.left.fst.fst.fst)
def bucket := b.checkRow.loop (bySize fixed_high) (constCode Fixed.left.fst.fst)
def upper := b.bucket.loop (byFuel (Fixed.right.inc (.num 1)))
  (constCode (Fixed.right.inc (.num 1)))
def round := b.lower.chain b.upper (live F Z)
def play := b.round.loop (byFuel Fixed.right.snd.snd) (constCode Fixed.right.snd.snd)

end Cells

end

/-! Upper rows read the current complementary bucket. Both loops
test against the live lengths. -/
section
variable {b : Cells F Z}
namespace Controls
variable (a : Controls b D m P r n)

section

include a

theorem check_row {q : ℕ} (v : m.Inspecting P k (k+1+q) i 0 s)
    (hk : k < n) (hq : q < k+1) (hi : i < m.width) :
    D.Runs b.checkRow (((header m r n,k),q),i) s (sweep (m.inspectOne k (k+1+q) i) m.width s)
      (fun t => 1+D.sizes t (2*k+1-(k+1+q))) := by
  let h := k+1+q
  have z : Line D m.width (m.Inspecting P k h i) (m.inspectOne k h i)
      (fun t => D.sizes t (2*k+1-h)) (fun _ _ => 1) := by
    refine ⟨?_,?_,fun _ _ p => p.1 _,fun _ _ => le_rfl,fun _ _ _ _ => le_rfl⟩
    · intro e t _ j l _
      rw [Model.inspectOne,a.vacant _ _ _ l]
      cases m.vl t h i <;> rfl
    · intro j t g hj u e
      have w := a.law.inspectOne_spec g (by unfold h; omega) (by unfold h; omega) hi hj
      rw [e] at w
      exact w
  have u := z.constant (d := constCode Fixed.left.fst.fst.fst)
    (a.toVisible.slots (a := (((header m r n,k),q),i)) fixed_low)
    (by rw [constCode_val];rfl) (fun j t hj g => a.inspect t k q i j hk hq hi hj g) v
  simpa only [h,Nat.mul_one,Cells.checkRow,bySize] using u

theorem bucket {q : ℕ} (v : m.Inspecting P k (k+1+q) 0 0 s) (hk : k < n) (hq : q < k+1) :
    D.Runs b.bucket ((header m r n,k),q) s (m.upperBucket k (k+1+q) s)
      (fun t => 1+D.sizes t (k+1+q)*(1+D.sizes t (2*k+1-(k+1+q)))) := by
  let h := k+1+q
  have z : Line D m.width (fun i => m.Inspecting P k h i 0)
      (fun i => sweep (m.inspectOne k h i) m.width) (fun t => D.sizes t h)
      (fun _ t => 1+D.sizes t (2*k+1-h)) := by
    refine ⟨?_,?_,fun _ _ p => p.1 h,fun _ _ => Nat.le_add_right _ _,
      fun _ _ _ p => Nat.add_le_add_left (p.1 _) _⟩
    · intro e t _ j l _
      apply sweep_null
      intro l'
      rw [Model.inspectOne,a.vacant _ _ _ l]
    · intro i t g hi u e
      have w := sweep_spec (m.Inspecting P k h i) m.width t g
        (H := m.Hit P) (f := m.inspectOne k h i) (fun _ hj _ d =>
          a.law.inspectOne_spec d (by unfold h; omega) (by unfold h; omega) hi hj)
      rw [e] at w
      exact Model.Inspecting.endRow w
  exact z.constant (a.toVisible.slots (a := ((header m r n,k),q)) fixed_high)
    (d := constCode Fixed.left.fst.fst) (by rw [constCode_val]; rfl)
    (fun i _ hi g => a.check_row g hk hq hi) v

end

/-! Lower rows inspect at most the basis prefix at odd levels. Even
the visits to inputs which have already been discovered are charged. -/
section

include a

theorem grow_row (v : m.Growing P k i 0 s) (hk : k < n) (hi : i < m.width) :
    D.Runs b.growRow ((header m r n,k),i) s (sweep (m.growOne k i) m.inputs s)
      (fun _ => 1+frontSize m.inputs r k) := by
  let L : S → ℕ := fun _ => frontSize m.inputs r k
  have z : Line D m.inputs (m.Growing P k i) (m.growOne k i) L (fun _ _ => 1) := by
    refine ⟨?_,?_,fun _ _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ _ _ => le_rfl⟩
    · intro q t h j l u
      unfold Model.growOne
      split
      next x y hx hy =>
        split
        next e =>
          obtain ⟨w,p⟩ := Bool.and_eq_true_iff.mp e
          exact ((a.ordered t k i j h.good ⟨x,y,hx,hy,w,p⟩ u).not_ge l).elim
        · rfl
      · rfl
    · intro j t g hj u e
      have w := a.law.growOne_spec g hi hj
      rw [e] at w
      exact w
  have q := z.constant (d := constCode Fixed.left.fst.snd.fst)
    (a.toVisible.check (a := ((header m r n,k),i)) fixed_front (fun _ _ _ => rfl))
    (by rw [constCode_val];rfl) (fun j t hj g => a.grow t k i j hk hi hj g) v
  simpa only [L,Nat.mul_one,Cells.growRow] using q

theorem lower (v : m.Ready P k s) (hk : k < n) :
    D.Runs b.lower (header m r n,k) s (m.lower k s)
      (fun t => 1+D.sizes t k*(1+frontSize m.inputs r k)) := by
  have z : Line D m.width (fun i => m.Growing P k i 0)
      (fun i => sweep (m.growOne k i) m.inputs) (fun t => D.sizes t k)
      (fun _ _ => 1+frontSize m.inputs r k) := by
    refine ⟨?_,?_,fun _ _ p => p.1 k,fun _ _ => Nat.le_add_right _ _,fun _ _ _ _ => le_rfl⟩
    · intro q t _ j l _
      apply sweep_null
      intro l'
      simp only [Model.growOne,a.vacant _ _ _ l]
    · intro i t g hi u e
      have w := sweep_spec (m.Growing P k i) m.inputs t g
        (H := m.Hit P) (f := m.growOne k i) (fun _ hj _ d => a.law.growOne_spec d hi hj)
      rw [e] at w
      exact Model.Growing.endRow w
  exact z.constant (a.toVisible.slots (a := (header m r n,k)) Fixed.right)
    (d := constCode Fixed.left.fst) (by rw [constCode_val]; rfl)
    (fun i _ hi g => a.grow_row g hk hi) v.start

end

end Controls
end

/-! Costs for all levels, retaining the overhead per bucket and per
outer row in addition to the cost for a pair of entries. -/
section

def cells (x : ℕ → ℕ) (k q : ℕ) := 1+x (k+1+q)*(1+x (2*k+1-(k+1+q)))
def bands (x : ℕ → ℕ) (k : ℕ) := 1+∑ q ∈ range (k+1), cells x k q
def across (m r : ℕ) (x : ℕ → ℕ) (k : ℕ) :=
  1+x k*(1+frontSize m r k)+bands x k
def effort (m r n : ℕ) (x : ℕ → ℕ) := 1+∑ k ∈ range n, across m r x k

theorem cells_mono {x y : ℕ → ℕ} (p : x ≤ y) (k q : ℕ) :
    cells x k q ≤ cells y k q :=
  Nat.add_le_add_left (Nat.mul_le_mul (p _) (Nat.add_le_add_left (p _) _)) _

theorem across_mono {x y : ℕ → ℕ} (p : x ≤ y) (m r k : ℕ) :
    across m r x k ≤ across m r y k := by
  unfold across bands
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (p _)) _)
    (Nat.add_le_add_left (sum_le_sum (fun i _ => cells_mono p k i)) _)

variable {b : Cells F Z}
namespace Controls
variable (a : Controls b D m P r n)
include a

theorem upper (v : m.Grown P k s) (hk : k < n) :
    D.Runs b.upper (header m r n,k) s (m.upper k s) (fun t => bands (D.sizes t) k) := by
  have z : Line D (k+1) (fun q => m.Inspecting P k (k+1+q) 0 0)
      (fun q => m.upperBucket k (k+1+q)) (fun _ => k+1)
      (fun q t => cells (D.sizes t) k q) := by
    refine ⟨fun _ _ _ _ l m => (m.not_ge l).elim,?_,fun _ _ _ => le_rfl,
      fun _ _ => Nat.le_add_right _ _,fun q _ _ p => cells_mono p.1 k q⟩
    intro q t g h u e
    have w := a.law.upperBucket_spec g (by omega) (by omega)
    rw [e] at w
    exact w
  exact z.runs (a.toVisible.check (a := (header m r n,k))
      (Fixed.left.seq (Fixed.right.inc (.num 1))) (fun _ _ _ => rfl))
    (d := constCode (Fixed.right.inc (.num 1))) (by rw [constCode_val])
    (fun _ _ hi g => a.bucket g hk hi) v.start

theorem round (v : m.Ready P k s) (hk : k < n) :
    D.Runs b.round (header m r n,k) s (m.round k s)
      (fun t => across m.inputs r (D.sizes t) k) := by
  refine Task.Runs.chain (f := m.upper k)
    (v := fun t => bands (D.sizes t) k) a.toVisible.live_ok
    (fun _ _ g => Nat.add_le_add_left (Nat.mul_le_mul_right _ (g.1 k)) _)
    (fun _ => Nat.le_add_right _ _) (a.lower v hk) ?_
  intro t e
  have g := a.law.lower_spec v
  rw [e] at g
  exact a.upper g hk

theorem play (v : m.Ready P 0 s) :
    D.Runs b.play (header m r n) s (m.rounds n s)
      (fun t => effort m.inputs r n (D.sizes t)) := by
  have z : Line D n (m.Ready P) m.round (fun _ => n)
      (fun k t => across m.inputs r (D.sizes t) k) := by
    refine ⟨fun _ _ _ _ l m => (m.not_ge l).elim,?_,fun _ _ _ => le_rfl,
      fun _ _ => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
      fun _ _ _ h => across_mono h.1 _ _ _⟩
    intro k t g h u e
    have w := a.law.round_spec g
    rw [e] at w
    exact w
  exact z.runs (a.toVisible.check (a := header m r n)
      (Fixed.left.seq Fixed.right.snd.snd) (fun _ _ _ => rfl))
    (d := constCode Fixed.right.snd.snd) (by rw [constCode_val]; rfl)
    (fun _ _ hi g => a.round g hi) v

end Controls

end

/-! Bounding the entire scheduling overhead by final slot counts, with
the upper product charged once per complementary pair of levels. -/
section
open UMP.HI.Model.Span

theorem total_both (n : ℕ) (x : ℕ → ℕ) :
    (∑ i ∈ range (2*n+1), x i) = total n 0 x + total n 1 x := by
  unfold total parity
  have eq : (fun i : ℕ => i%2 = 1) = (fun i => ¬i%2 = 0) := by
    funext i; apply propext; omega
  have e : ((range (2*n+1)).filter fun i => i%2 = 1) =
      ((range (2*n+1)).filter fun i => ¬i%2 = 0) := by
    ext i; simp only [mem_filter,eq]
  rw [e,sum_filter_add_sum_filter_not]

theorem extra (x : ℕ → ℕ) (k : ℕ) :
    (∑ q ∈ range (k+1), cells x k q) =
      (k+1) + (∑ q ∈ range (k+1), x (k+1+q)) + upperCost k x := by
  simp only [cells,Nat.mul_add,Nat.mul_one,sum_add_distrib,sum_const,card_range,
    smul_eq_mul,upperCost]
  omega

theorem across_bound (x : ℕ → ℕ) (u r : ℕ) (hk : k < n)
    (e : total n 0 x ≤ r) (o : total n 1 x ≤ u) :
    across u r x k ≤ 2+n+2*(r+u)+roundCost (frontSize u r) k x := by
  have sub : (∑ q ∈ range (k+1+(k+1)), x q) ≤ ∑ i ∈ range (2*n+1), x i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; exact Nat.zero_le _)
  rw [sum_range_add,total_both] at sub
  have t : x k ≤ ∑ i ∈ range (k+1), x i := by rw [sum_range_succ];omega
  rw [across,bands,extra x k,Nat.mul_add,Nat.mul_one,roundCost]
  omega

theorem effort_bound (x : ℕ → ℕ) (u r : ℕ) (hr : 0 < r) (hn : n ≤ r)
    (e : total n 0 x ≤ r) (o : total n 1 x ≤ u) :
    effort u r n x ≤ 9*r*(r+u) := by
  have lo : ∀ j, j%2 = 0 → frontSize u r j ≤ u := by
    intro j h; simp [frontSize,h]
  have hi : ∀ j, j%2 = 1 → frontSize u r j ≤ r := by
    intro j h; simp [frontSize,h]
  have q := rounds_sum (k := n) x lo hi
  have z : roundsCost (frontSize u r) n x ≤ r*u+u*r+r*u :=
    (Nat.le_add_right _ _).trans (q.trans (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_right _ e) (Nat.mul_le_mul_right _ o))
      (Nat.mul_le_mul e o)))
  have h := sum_le_sum (s := range n) (fun k hk => across_bound x u r (mem_range.mp hk) e o)
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at h
  unfold effort
  unfold roundsCost at z
  nlinarith [Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.add_le_add_left hn 2) (2*(r+u))),
    Nat.mul_le_mul_right r hr]

end

end NR53.Cursor
