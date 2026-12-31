import NR53.TieLabMidPrinted
import NR53.TieLabSpanWalk

/-! Projection to the external entries gives the view of the physical old roots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}

section
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}
variable {a R T : ℕ} {v v' : Grid F}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}

def outside (g : Fin n → Fin n) (K : Matrix (Fin n) (Fin n) F) :=
  Matrix.of fun i j => if g i = g j then 0 else K i j

theorem outside_alt (g : Fin n → Fin n) (a : Alt K) : Alt (outside g K) := by
  apply Wedge.alt_of_entries
  · intro i;simp [outside]
  intro i j
  by_cases e : g i = g j
  · simp [outside,e]
  simp [outside,e,Ne.symm e,a.entry i j]

theorem Roots.view (v : Roots root g color p h K M) :
    View (Uncut.change K M) root h g (outside g K) (fun i => M (axis F i)) := by
  refine ⟨v.fixed,v.trees,?_⟩
  intro i j e
  apply (v.localMap i).local_eq (v.localMap j)
  intro k a m b
  exact (ite_eq_right (show g k ≠ g m from fun t => e
    ((show g k = g i from a).symm.trans (t.trans (show g m = g j from b))))).symm

theorem Roots.shelfFamily (v : Roots root g color p h K M) :
    ∃ P : Fin n → FamilyOut F (Fin n), ∀ k, g k = k →
      Shelf (Branched.signs color) p h k (Reader.part g k) (P k) := by
  choose! P t using v.shelves
  exact ⟨P,t⟩

/-! The extraction uses the prescribed widths and never increases a branch length. -/
section
open Phys.Reader

theorem shown (l : (Repair.printed z).1.1 = n) (e : Proper n z) :
    Roll.Shows (Roll.layer z) (Branched.signs (shade n z)) (evalAt n z.1.1.1.2)
      (piles n z) (currentPin n z) := by
  refine ⟨l,?_,e,fun _ => rfl,fun _ => Pile.Same.refl _⟩
  intro i
  simp [Branched.signs,shade,Hubs.side,Roll.layer,Repair.printed]
  rfl

theorem Roots.bound (l : (Repair.printed z).1.1 = n) (e : Proper n z)
    (v : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (i : Fin n) :
    Collect.ByOwner.spanAt (Collect.extract (Roll.layer z)) i.val ≤ Repair.length (piles n z i) := by
  obtain ⟨P,m⟩ := v.shelfFamily
  exact Collect.ByOwner.span_full (T:=P) v.view v.valid (shown l e) (fun _ x => m _ x.2) i

end

end

/-! All prior levels keep ordinary and protected axes separated. -/
section
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}
variable {R T : ℕ}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}
variable {r : Layer F n} {h' : Fin n → Pile F} {w : Fin n → Bool}
  {D₀ : Plate F n} {P₁ : FamilyOut F (Fin n)} {m : ℕ}
variable {a k₀ : ℕ} {v v' : Grid F} {e : Segment} {y₀ y₁ : Atlas F}
  {z₀ : Cabinet F} {ξ ξ' : ℕ → Fin n → F}
  {book book' : Mem Segment}
variable {S : Outline F n} {f₀ : Fin n → ℕ}
open Phys.Bands Branched.Rescan
variable {δ δ' : Fin n → ℕ} {x₀ x₁ : Pencil F}

structure Separate (L : Set (Fin n)) (g : Fin n → Fin n) (h : Fin n → Pile F) : Prop where
  closed : ∀ i, i ∈ L ↔ g i ∈ L
  flat : ∀ i ∉ L, (h i).2.1 = 0

theorem Cursor.above (t : Cursor z T g h f₀ δ) (p : Proper n z)
    (e : g i = g j) : currentPin n z i = currentPin n z j :=
  Fin.ext ((p i).symm.trans (((t.common i j e).2.2 0 (Nat.zero_le _)).trans (p j)))

theorem Separate.thin (w : Separate L (currentPin n z) (piles n z))
    (t : Cursor z T g h f₀ δ) (p : Proper n z) (fixed : ∀ i, g (g i) = g i) :
    Separate L g h := by
  constructor
  · intro i
    rw [w.closed i,w.closed (g i),t.above p (fixed i)]
  intro i e
  have a : Level.depth z i.val = 0 := w.flat i e
  rw [t.past,Level.past_depth,a,Nat.zero_sub]

theorem Cursor.shorten (t : Cursor z T g h f₀ δ)
    (i : Fin n) : Repair.length (h i) ≤ Repair.length (piles n z i) := by
  have l (k) (u : k ≤ Level.depth z i.val) :
      Repair.length (Level.past z k i) ≤ Repair.length (piles n z i) := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have e : 0 < (Level.past z k i).2.1 := by rw [Level.past_depth];omega
      have s := ih (Nat.le_of_succ_le u)
      rw [length_pop e] at s
      rw [Level.past_lower]
      exact (Nat.le_add_left _ _).trans s
  rw [t.past]
  exact l _ (t.bounded i)

/-! An arbitrary valid correction preserves a protected zero-length pile. -/
section
variable {U₀ : Target F X n}

theorem Separate.preserved (w : Separate L g h) (hValid : ∀ i, TrueDepth (h i))
    (z₁ : Corrected U₀ g p h K D y₀) :
    Separate L (currentPin n y₀.1) (piles n y₀.1) := by
  obtain ⟨_,u,_⟩ := z₁.table
  obtain ⟨_,_,_,_,_,A,t,v,a⟩ := u.listed
  constructor
  · intro i
    rw [v,w.closed i,w.closed (Wedge.home A i),Wedge.home,a _ _ (A.own _)]
  intro i e
  have b := z₁.time i
  have d := t.valid i
  have h₀ : (h i).1 = 0 := (hValid i).head.mpr (w.flat i e)
  rw [Repair.length,Repair.length,h₀,w.flat i e] at b
  simp only [sum_range_zero,add_zero,Nat.cast_zero,Nat.cast_add] at b
  have := abs_nonneg (leafPrice n y₀.1 i - U₀.init i)
  exact d.head.mp (by omega)

end

/-! The stopped forest respects protected labels, and every pile is no longer than its original. -/
set_option maxHeartbeats 920000 in
theorem descend_on (q : (Repair.printed z).1.1 = n) (u : Proper n z)
    (b : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (w : Separate L (currentPin n z) (piles n z)) (T : ℕ) :
    let y := Pencil.passes z T T
    ∃ C N, Terminal z T (initial n z K) root (Uncut.change K M) y C N ∧
      Separate L (currentPin n y.cabinet) (piles n y.cabinet) ∧
      ∀ i : Fin n, Repair.length (piles n y.cabinet i) ≤ Repair.length (piles n z i) := by
  obtain ⟨δ,g,⟨p,h,C,N,f,d,v,c,m,e,y⟩,a⟩ := observe_prefix q u b T T
  have t := d.pin_eq
  have k := d.price
  have l := d.stack
  subst g p h
  exact ⟨C,N,⟨Pencil.pass_dims _ _ _,d.proper,v,m,e,fun i _ x => c.visible (b.valid i) a x,y⟩,
    w.thin c u v.fixed,c.shorten⟩

theorem terminal_roots (t : Terminal z T S root J x₀ K M) :
    Roots root (currentPin n x₀.cabinet) (shade n x₀.cabinet) (evalAt n x₀.cabinet.1.1.1.2)
      (piles n x₀.cabinet) K M := by
  have e : shade n x₀.cabinet = shade n z := by
    change Hubs.side (small n x₀.dims.2) = _
    rw [t.width];rfl
  rw [e]
  exact t.trees

theorem terminal_width (t : Terminal z T S root J x₀ K M) :
    (Repair.printed x₀.cabinet).1 = (Repair.printed z).1 := t.width

end

end NR53.Repair.Actual.Middle
