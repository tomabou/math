import NR53.TieLabMidResumeAt

/-! One parent step recovers the old bound and transports every pending source vector. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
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

section
variable {U₀ : Target F X n}

set_option maxHeartbeats 850000 in
theorem Corrected.parent (l : Corrected U₀ r.child r.price h' (transport r.change K) D y₀)
    (q : SoundAt r.top r.price r.child (transport r.change K))
    (d₀ : Division r h h') (b₀ : r.side = U₀.color)
    (m : ∀ i, r.hours i ≤ T) (t : AtRoot r e)
    (a : Rows ξ' (R+1) D y₀.1) (c : ShiftRows r ξ ξ' R) :
    let y := climbUp y₀ R T e
    ∃ D', Corrected U₀ r.top r.old h K D' y ∧ Rows ξ R D' y.1 := by
  obtain ⟨z,v⟩ := y₀
  obtain ⟨M,u,o⟩ := l.table
  obtain ⟨G,N,j,w⟩ := u.ascend (root_fits l b₀ t) m q l.localD l.prices
    (root_color l b₀) (a.signal c)
  exact ⟨_,l.close d₀ b₀ j w o,a.step c j⟩

end

/-! The saved segment, its residual trial row and the older rows give the induction step for the inverse traversal. -/
section
variable {S : Outline F n}

theorem Resume.step (l : Resume S r.side T R book ξ r.top r.old h K)
    (q : SoundAt r.top r.price r.child (transport r.change K))
    (d₀ : Division r h h')
    (m : ∀ i, r.hours i ≤ T) (t : AtRoot r (book' R))
    (u : ∀ k < R, book' k = book k) (c : ShiftRows r ξ ξ' R) :
    Resume S r.side T (R+1) book' ξ' r.child r.price h' (transport r.change K) := by
  intro X U₀ b D y z a
  obtain ⟨G,w,f⟩ := z.parent q d₀ b m t a c
  rw [rewind_step T u rfl]
  exact l X U₀ b G _ w f

end

/-! The descent state saves linear arrays of pins, prices, physical stacks and the remaining branch allowances. -/
section
variable {S : Outline F n} {f₀ : Fin n → ℕ}

section

abbrev Pencil (F : Type) := (((ℕ × ℕ) × Segment) × Mem (Pile F)) × Mem ℕ × Mem Segment × Grid F

namespace Pencil

def dims (a : Pencil F) := a.1.1.1
def segment (a : Pencil F) := a.1.1.2
def pin (a : Pencil F) := a.segment.1
def price (a : Pencil F) := a.segment.2
def stack (a : Pencil F) := a.1.2
def funds (a : Pencil F) := a.2.1
def saved (a : Pencil F) := a.2.2.1
def trials (a : Pencil F) := a.2.2.2

def seed (z : Cabinet F) (T : ℕ) : Pencil F :=
  ((((Repair.printed z).1,(Repair.printed z).2.1,z.1.1.1.2),z.2),
    (fun _ => T),(fun _ => ((fun _ => 0),fun _ => 0)),fun _ _ => 0)

def flag (a : Pencil F) (b : Bool) (i : ℕ) :=
  let j := a.pin i
  decide (decide (j < a.dims.2) = b ∧ 0 < (a.stack j).1 ∧ (a.stack j).1 ≤ a.funds j)

def hours (a : Pencil F) (b : Bool) (i : ℕ) :=
  if a.flag b i then (a.stack i).1 else 0
def coeff (a : Pencil F) (b : Bool) (i : ℕ) :=
  if a.flag b i then (Pile.top (a.stack i)).2.2.1 else 0
def newPin (a : Pencil F) (b : Bool) (i : ℕ) :=
  if a.flag b i then (Pile.top (a.stack i)).2.1 else a.pin i
def newPile (a : Pencil F) (b : Bool) (i : ℕ) :=
  if a.flag b i then Pile.pop (a.stack i) else a.stack i
def newPrice (a : Pencil F) (b : Bool) (i : ℕ) :=
  a.price i + Phys.adjust i (a.pin i) (a.hours b i)
def newFunds (a : Pencil F) (b : Bool) (i : ℕ) :=
  a.funds i - a.hours b i

end Pencil

end

/-! A descent appends one source row and applies the new plate to the previous rows. -/
namespace Pencil

def newColumn (a : Pencil F) (b : Bool) (R k i : ℕ) :=
  if k = R then
    if a.flag b i then (if i = a.pin i then 1 else 0) + a.coeff b i else 0
  else a.trials k i + a.coeff b i * a.trials k (a.pin i)

def take (a : Pencil F) (b : Bool) (R : ℕ) : Pencil F :=
  let n := a.dims.1
  (((a.dims,tab 0 n (a.newPin b),tab 0 n (a.newPrice b)),
    tab (blankPile F) n (a.newPile b)),tab 0 n (a.newFunds b),
    store a.saved R a.segment,rectangle (R+1) n (a.newColumn b R))

def heap (n : ℕ) (a : Pencil F) := fun i : Fin n => a.stack i.val
def head (n : ℕ) (a : Pencil F) (i : Fin n) :=
  if e : a.pin i.val < n then (⟨a.pin i.val,e⟩ : Fin n) else i
def ring (n : ℕ) (a : Pencil F) := fun i : Fin n => a.funds i.val
def vectors (n : ℕ) (a : Pencil F) := fun j => plainRow n (a.trials j)

structure LoadedAt (a : Pencil F) (g : Fin n → Fin n) (color : Fin n → Bool)
    (p : Fin n → ℤ) (h : Fin n → Pile F) (f : Fin n → ℕ) : Prop where
  width : a.dims.1 = n
  side : ∀ i : Fin n, decide (i.val < a.dims.2) = color i
  pin : ∀ i : Fin n, a.pin i.val = (g i).val
  price : evalAt n a.price = p
  stack : heap n a = h
  funds : ring n a = f

/-! The stored allowance, pivot color and stack determine exactly the scheduled releases. -/
section
variable {z₁ : Pencil F} (u : LoadedAt z₁ g color p h f₀)

section

include u

theorem LoadedAt.pile (i : Fin n) : z₁.stack i.val = h i := congrFun u.stack i

theorem LoadedAt.amount (i : Fin n) : z₁.funds i.val = f₀ i := congrFun u.funds i

theorem LoadedAt.pin_eq : head n z₁ = g := by
  ext i
  have l : z₁.pin i.val < n := by rw [u.pin];exact Fin.isLt _
  rw [head,dite_eq_left l]
  exact u.pin i

theorem LoadedAt.flag (i : Fin n) (b : Bool) :
    z₁.flag b i.val = scheduled h color b f₀ (g i) := by
  simp only [Pencil.flag,u.pin,u.side,u.pile,u.amount,scheduled]

theorem LoadedAt.hours (i : Fin n) (b : Bool) :
    z₁.hours b i.val = dropTime (scheduled h color b f₀) h g i := by
  rw [Pencil.hours,u.flag,u.pile];rfl

theorem LoadedAt.coeff (i : Fin n) (b : Bool) :
    z₁.coeff b i.val = dropScalar (scheduled h color b f₀) h g i := by
  rw [Pencil.coeff,u.flag,u.pile];rfl

end

/-! Reading each selected head realizes the next old forest without matrix operations. -/
section

include u

theorem LoadedAt.next_pin (v : Roots root g color p h K M) (i : Fin n) (b : Bool) :
    z₁.newPin b i.val = ((nextLayer v b f₀).child i).val := by
  rw [newPin,u.flag,u.pile,u.pin]
  change _ = (dropPin (scheduled h color b f₀) h g i).val
  by_cases l : scheduled h color b f₀ (g i) = true
  · obtain ⟨_,_,_,d₀⟩ := v.branch (v.fixed i) (of_decide_eq_true l).2.1
    rw [ite_eq_left l,child_pin d₀ l (i:=i) rfl,d₀.points.head i rfl]
  rw [ite_eq_right l,dropPin,ite_eq_right l]

theorem LoadedAt.next_price (v : Roots root g color p h K M) (i : Fin n) (b : Bool) :
    z₁.newPrice b i.val = (nextLayer v b f₀).price i := by
  rw [newPrice,u.pin,u.hours,show z₁.price i.val = p i from congrFun u.price i]
  rfl

theorem LoadedAt.next_pile (i : Fin n) (b : Bool) :
    z₁.newPile b i.val = dropPile (scheduled h color b f₀) h g i := by
  rw [newPile,u.flag,u.pile];rfl

end

/-! The complete next arrays and the saved frame agree with the mathematical layer. -/
section

include u

theorem LoadedAt.next (v : Roots root g color p h K M) (b : Bool) (R : ℕ) :
    let r := nextLayer v b f₀
    LoadedAt (z₁.take b R) r.child color r.price (dropPile (scheduled h color b f₀) h g)
      (fun i => f₀ i - r.hours i) := by
  refine ⟨u.width,u.side,?_,?_,?_,?_⟩
  · intro i
    change tab 0 z₁.dims.1 (z₁.newPin b) i.val = _
    rw [u.width,tab_in _ _ i.isLt,u.next_pin v]
  · funext i
    change tab 0 z₁.dims.1 (z₁.newPrice b) i.val = _
    rw [u.width,tab_in _ _ i.isLt,u.next_price v]
  · funext i
    change tab (blankPile F) z₁.dims.1 (z₁.newPile b) i.val = _
    rw [u.width,tab_in _ _ i.isLt,u.next_pile]
  funext i
  change tab 0 z₁.dims.1 (z₁.newFunds b) i.val = _
  rw [u.width,tab_in _ _ i.isLt,newFunds,u.amount,u.hours]
  rfl

theorem LoadedAt.save (v : Roots root g color p h K M) (b : Bool) (R : ℕ) :
    AtRoot (nextLayer v b f₀) ((z₁.take b R).saved R) := by
  change AtRoot _ (store z₁.saved R z₁.segment R)
  simp only [store]
  exact ⟨u.pin,u.price⟩

end

end

end Pencil

/-! The new trial vector is the pivot column of the selected shears and zero on all waiting groups. -/
section

theorem source_value (r : Layer F n) (i : Fin n) :
    r.source i =
      if 0 < r.hours i then (if i.val = (r.top i).val then 1 else 0) + r.scalar i else 0 := by
  by_cases e : i = r.top i
  · have f := congrArg Fin.val e
    have z : axis F i (r.top i) = 1 := by rw [← e];simp [axis]
    simp only [Layer.source,Layer.change,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,z]
    simp [f,axis]
  have v : i.val ≠ (r.top i).val := fun t => e (Fin.ext t)
  simp [Layer.source,Layer.change,v,axis,Ne.symm e]

namespace Pencil
variable {z₁ : Pencil F} (u : LoadedAt z₁ g color p h f₀)
include u

theorem LoadedAt.flag_iff (v : Roots root g color p h K M) (i : Fin n) (b : Bool) :
    z₁.flag b i.val = true ↔ 0 < (nextLayer v b f₀).hours i := by
  change _ ↔ 0 < dropTime (scheduled h color b f₀) h g i
  rw [u.flag,dropTime]
  split
  next e => rw [v.top_size i];exact iff_of_true e (of_decide_eq_true e).2.1
  next e => simp [e]

end Pencil

end

/-! Appending one row and shearing the old rows implement exactly the shift of the pending sources. -/
namespace Pencil

section
variable {z₁ : Pencil F} (u : LoadedAt z₁ g color p h f₀)

include u

theorem LoadedAt.last (v : Roots root g color p h K M) (b : Bool) (R : ℕ) :
    vectors n (z₁.take b R) R = (nextLayer v b f₀).source := by
  ext i
  change rectangle (R+1) z₁.dims.1 (z₁.newColumn b R) R i.val = _
  rw [u.width,rectangle_in _ (Nat.lt_succ_self _) i.isLt,newColumn,ite_eq_left (rfl : R = R),
    source_value]
  simp only [u.flag_iff v,u.coeff,u.pin]
  rfl

theorem LoadedAt.previous (v : Roots root g color p h K M) (b : Bool) (e : k₀ < R) :
    vectors n (z₁.take b R) k₀ = (nextLayer v b f₀).change *ᵥ vectors n z₁ k₀ := by
  ext i
  change rectangle (R+1) z₁.dims.1 (z₁.newColumn b R) k₀ i.val = _
  rw [u.width,rectangle_in _ (Nat.lt_succ_of_lt e) i.isLt,newColumn,ite_eq_right e.ne,
    Layer.apply,u.coeff,u.pin]
  rfl

end

/-! Every prefix of the saved history can lift any corrected lower table. -/
theorem saved_prefix (z : Pencil F) (b : Bool) (e : k₀ < R) :
    (z.take b R).saved k₀ = z.saved k₀ := ite_eq_right e.ne

theorem LoadedAt.advance {z₁ : Pencil F} (u : LoadedAt z₁ g color p h f₀)
    (v : Roots root g color p h K M)
    (q : Resume S color T R z₁.saved (vectors n z₁) g p h K)
    (b : Bool) (m : ∀ i, (nextLayer v b f₀).hours i ≤ T) :
    let y := z₁.take b R
    let r := nextLayer v b f₀
    Resume S color T (R+1) y.saved (vectors n y) r.child r.price
      (dropPile (scheduled h color b f₀) h g) (transport r.change K) := by
  have a := divide v (scheduled_select h g color b f₀)
  exact q.step (r:=nextLayer v b f₀) (a.siblings v) a m (u.save v b R)
    (fun _ e => saved_prefix _ _ e) ⟨u.last v b R,fun _ e => u.previous v b e⟩

/-! An initial physical cabinet needs no copied stack contents. A round performs the two pivot colors in order. -/
theorem prepared (u : (Repair.printed z).1.1 = n) (a : Proper n z) (T : ℕ) :
    LoadedAt (seed z T) (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z)
      (fun _ => T) := by
  refine ⟨u,?_,a,rfl,rfl,rfl⟩
  intro i
  change decide (i.val < (Repair.printed z).1.2) = shade n z i
  simp [shade,Hubs.side]

def passes (z : Cabinet F) (T : ℕ) := scan (seed z T)
  (fun k y => (y.take false (2*k)).take true (2*k+1))

end Pencil

end

end NR53.Repair.Actual.Middle
