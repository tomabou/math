import NR53.RestitchView
import NR53.ReplayName
import NR53.RefillForest

/-! The concrete postorder record supplies the exact fields used for a page. Stored full contacts are tested at the old price on demand. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}

section
open Wedge.Recover Wedge.Replay Skew.Hubs
variable {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U}
  {R : Hubs D H} {S : Set H} {M : Finset (Fin n)} {π q s : Fin n → ℤ}
  {X : Set (Fin n)} {v : Fin n → F} {A : Form F (Fin n → F)}
  {Q : H → Tagged F (Fin n) (Fin p)} {a : Fin n → Fin p → Prop} {t : ℤ}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

section

structure Record (x : Refill.File F) (o : ℕ) (R : Hubs D H) (S : Set H) (q : Fin n → ℤ)
    (j : Fin n) (t : ℤ) (v : Fin n → F) (A : Form F (Fin n → F)) : Prop where
  width : x.width = n
  rows : x.rows ≤ n
  order : Ordered R S j (small n x.rows)
  known : ∃ π s B, (Refill.tag x n).Known o (domain R S) π q s t j v B
  head : ∀ i, R.ofAxis i ∈ S → (x.cell i.val o).1 = (R.hub (R.ofAxis i)).val
  base : ∀ i, R.ofAxis i ∉ S → x.root i.val = (R.hub (R.ofAxis i)).val
  live : ∀ i ∈ domain R S, x.price n o i = q i
  norm : v j = 1
  inj : Function.Injective R.tip
  line : D.c = Spin.atPrice q j v
  mat : ∀ i k, D.B i k = if q i + q k = 0 then A.val (axis F i) (axis F k) else 0
  stored : StoredAt n x.rows x.blocks o (domain R S) A

namespace Record
variable (c : Record x o R S q j t v A)
  (u : ∀ k ∈ S, Badge a (IndexStack.memory (run x p tip o).2 (small n x.rows) (tones n x.rows))
    (tones n x.rows) q (x.pile n o) (R.hub k) {i | R.ofAxis i = k} (Q k))
include c
theorem view (p : ℕ) (tip : Mem ℕ) :
    let b := (event x p tip o).bind
    Survey.Matches b.1 R S j (side (small n x.rows)) (fun k => (b.slot (R.hub k).val).head.1) := by
  obtain ⟨_,_,_,e⟩ := c.known
  exact matches_view c.width p tip c.rows e c.order.pin c.head c.base

theorem crosses (i k : Fin n) (m : R.ofAxis i ∈ S) (h : R.ofAxis k ∈ S)
    (y : side (small n x.rows) i = true) (z : side (small n x.rows) k = false) :
    (if x.price n o i + x.price n o k = 0 then x.blocks o i.val k.val else 0) = D.B i k := by
  have l : i.val < x.rows := by simpa [side,small] using y
  have b : ¬k.val < x.rows := by simpa [side,small] using z
  rw [c.live _ m,c.live _ h,c.stored i m l k h,ite_eq_right b,c.mat]

include u
theorem old (k : H) (h : k ∈ S) :
    Badge a (IndexStack.memory (run x p tip o).2 (small n x.rows) (tones n x.rows))
      (tones n x.rows) (x.price n o) (x.pile n o) (R.hub k) {i | R.ofAxis i = k} (Q k) :=
  move c.width le_rfl (fun i => prices_odd i _) (u k h)
    (fun i m => c.live i (show R.ofAxis i ∈ S by rw [show R.ofAxis i = k from m];exact h))
    (fun _ _ => rfl)

set_option maxHeartbeats 1000000 in
theorem page :
    let b := (event x p tip o).bind
    Packing.Frame c.order.toLocalized.block (R.ofAxis j) j (side (small n x.rows)) Q (x.price n o)
      (tones n x.rows) (b.cards j.val) b.2.2.2.2 b.coeff := by
  let z := event x p tip o
  have f := c.view p tip
  have g := c.order.toLocalized.family
  have r := c.order.toLocalized.row
  obtain ⟨_,_,_,e⟩ := c.known
  refine ⟨c.order.pin,by rw [r];exact c.order.norm,c.order.clean,?_,?_,?_,fun i => painted i _,c.order.grade,?_,?_,?_⟩
  · rw [g]
    exact fun k h => (u k h).empty
  · rw [g]
    exact fun k h => (c.old u k h).shelf.real (fun i => prices_odd i _)
  · rw [g,← eval c.width p tip o]
    exact Packing.Bind.archive (x:=z.bind) f c.order.slim c.inj
  · rw [r]
    exact c.order.mono
  · rw [g,r,c.line]
    exact fun i h => (Packing.Bind.weights (x:=z.bind) f i).trans
      (normalized c.width p tip e c.norm c.live c.order.pin h)
  rw [g]
  exact fun i k m h _ => c.crosses i k m h

end Record

end

/-! Attach the new page to the first free indexed cell, with its just-proved semantic history. This proof applies to every admissible finite model of that history. -/
namespace Record
variable (c : Record x o R S q j t v A)
  (u : ∀ k ∈ S, Badge a (IndexStack.memory (run x p tip o).2 (small n x.rows) (tones n x.rows))
    (tones n x.rows) q (x.pile n o) (R.hub k) {i | R.ofAxis i = k} (Q k))

include c

include u

set_option maxHeartbeats 1400000 in
theorem log (lim : n ≤ 4*(massOf (small n x.rows)+p+1)) (nam : p ≤ n)
    (real : Realizes (stretch q j t) (tones n x.rows)
      (forget (mount c.order.toLocalized.block (R.ofAxis j) j v A Q)) (stars F j (domain R S))) :
    IndexStack.memory (run x p tip (o+1)).2 (small n x.rows) (tones n x.rows)
      (stretch q j t) j (x.pile n (o+1) j).2.1 (domain R S)
      (mount c.order.toLocalized.block (R.ofAxis j) j v A Q) := by
  let z := event x p tip o
  let G := c.order.toLocalized.block
  have g : G.together (R.ofAxis j) = (fun k => k ∈ S) := c.order.toLocalized.family
  have e₀ : {k | G.together (R.ofAxis j) k} = S := by rw [g];rfl
  have r : RowStep G (R.ofAxis j) j (side (small n x.rows)) Q (x.price n o) (stretch q j t)
      (tones n x.rows) (z.bind.cards j.val) z.bind.2.2.2.2 z.bind.coeff A v := by
    refine ⟨c.page u,⟨-t,?_⟩,?_⟩
    · rw [g]
      intro i m d
      simp [stretch,Ne.symm d,sub_eq_add_neg,c.live i m]
    rw [g]
    exact real
  obtain ⟨Y,y⟩ := Replay.prior (b:=z.bind) (R:=R) (S:=S) (Q:=Q)
    (ht:=fun i => (x.pile n o i).2.1) (d:=(run x p tip o).2)
    (fun k h => (c.old u k h).item) (slot c.width p tip o) rfl rfl
  have w := written c.width p tip o j
  obtain ⟨_,_,_,e⟩ := c.known
  have d : (x.pile n (o+1) j).2.1 = (x.pile n o j).2.1+1 := by
    rw [filled e c.order.pin (c.head _ c.order.pin)]
    rfl
  rw [d]
  exact y.write c.order (c.view p tip) r (large z _) rfl rfl
    (by rw [w,store_same]) e₀ (positive x p tip o) lim nam

end Record

end

/-! The previous pivot is a priority candidate exactly if its most recent active group is wide. This specification is a predicate on the postorder file, not a new input. -/
section
open Wedge.Recover Phys.Reader
open scoped Classical
variable {a : Fin n → Fin p → Prop} {root f g : Fin n → Fin n} {k : Fin n}
  {π q s t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F} {X : Set (Fin n)}
  {α β : Spin.Structure (Fin n)} {P₀ P₁ : FamilyOut F (Fin n)}
  {A : Form F (Fin n → F)}
  {B B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : Tagged F (Fin n) (Fin p)} {Q R : Fin n → Tagged F (Fin n) (Fin p)} {b : Bool}

def favored (x : Refill.File F) (n : ℕ) (i : Fin n) : ℕ → Prop
  | 0 => False
  | o+1 => if Selected x n o i then (x.flags o).1 = i.val ∧
      IndexStack.wide i {k | Selected x n o k} else favored x n i o

def extent (x : Refill.File F) (n : ℕ) (i : Fin n) : ℕ → ℕ
  | 0 => 2
  | o+1 => if Selected x n o i then {k | Selected x n o k}.ncard else extent x n i o

def LateAt (x : Refill.File F) (n o : ℕ) (i : Fin n) :=
  Selected x n o i ∧ {k | Selected x n o k}.ncard < 2*extent x n i o

def Priority (x : Refill.File F) (n : ℕ) :=
  ∀ o < x.count, ∀ j : Fin n, (x.flags o).1 = j.val →
    ∀ i : Fin n, Selected x n o i → favored x n i o →
      x.price n o i = x.price n o j → x.vectors o i.val ≠ 0 →
      extent x n j o ≤ extent x n i o → favored x n j o

/-- The execution determines the entire sequence of orders. Only its last
permutation is needed by the following move. -/
structure Ordering (x : Refill.File F) (n : ℕ) (ρ : ℕ → Fin n → ℕ) : Prop where
  inj : ∀ o ≤ x.count, Function.Injective (ρ o)
  same : ∀ o < x.count, ∀ i j, (LateAt x n o i ↔ LateAt x n o j) →
    ρ o i < ρ o j → ρ (o+1) i < ρ (o+1) j
  later : ∀ o < x.count, ∀ i j, ¬ LateAt x n o i → LateAt x n o j →
    ρ (o+1) i < ρ (o+1) j
  best : ∀ o < x.count, ∀ j : Fin n, (x.flags o).1 = j.val →
    ∀ i : Fin n, Selected x n o i →
      x.price n o i = x.price n o j → x.vectors o i.val ≠ 0 →
      extent x n i o ≤ extent x n j o ∧ (extent x n i o = extent x n j o →
        (favored x n i o → favored x n j o) ∧ (¬ favored x n j o → ρ o i ≤ ρ o j))

theorem Ordering.priority {ρ : ℕ → Fin n → ℕ} (a : Ordering x n ρ) : Priority x n := by
  intro o h j b i w z t v e
  have u := a.best o h j b i w t v
  exact (u.2 (le_antisymm u.1 e)).1 z

theorem extent_away (w : o ≤ m) (e : ∀ k, o ≤ k → k < m → ¬Selected x n k i) :
    extent x n i m = extent x n i o := by
  induction w with
  | refl => rfl
  | @step k l ih =>
    rw [extent,ite_eq_right (e _ l (Nat.lt_succ_self _))]
    exact ih (fun d h u => e _ h (Nat.lt_succ_of_lt u))

theorem extent_new (e : (Refill.tag x n).Known o X π q s l j v B) (m : i ∈ X) :
    extent x n i (o+1) = X.ncard := by
  have h : Selected x n o i := (e.area i).mpr m
  have z : {k | Selected x n o k} = X := Set.ext e.area
  rw [extent,ite_eq_left h,z]

theorem unchanged (w : o ≤ m) (e : ∀ k, o ≤ k → k < m → ¬Selected x n k i) :
    favored x n i m ↔ favored x n i o := by
  induction w with
  | refl => rfl
  | @step k l ih =>
    rw [favored,ite_eq_right (e _ l (Nat.lt_succ_self _))]
    exact ih (fun d h u => e _ h (Nat.lt_succ_of_lt u))

theorem not_yet (e : (Refill.tag x n).Fresh o X) (m : i ∈ X) : ¬favored x n i o :=
  (unchanged (Nat.zero_le _) (fun _ _ h => e _ h _ m)).not.mpr id

theorem prior_flag (e : (Refill.tag x n).Span o m X) (w : o ≤ m) (u : i ∉ X) :
    favored x n i m ↔ favored x n i o :=
  unchanged w (fun _ h t r => u (e.inside _ h t _ r))

theorem raised_flag (e : (Refill.tag x n).Known o X π q s l j v B) (m : i ∈ X) :
    favored x n i (o+1) ↔ i = j ∧ IndexStack.wide i X := by
  have h : Selected x n o i := (e.area i).mpr m
  have b : (x.flags o).1 = j.val := e.pin
  have y : {k | Selected x n o k} = X := Set.ext e.area
  rw [favored,ite_eq_left h,b,y,Fin.val_inj,eq_comm]

end

end NR53.Branched.Restitch
