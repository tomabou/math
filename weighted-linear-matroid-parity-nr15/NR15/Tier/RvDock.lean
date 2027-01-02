import NR15.Tier.RuPencil
import NR53.TieLabMidObserveAll
import NR53.PrefixCell

/-! The protected bottom supplied by the global descent. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical Branched.Rescan.Period
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h h' : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
variable {a R T : ℕ} {v v' : Grid F}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}

open Phys.Bands Branched.Rescan
variable {δ δ' f₀ f₁ : Fin n → ℕ} {x₀ x₁ : Pencil F} {S : Outline F n}
  {r : Layer F n} {m : ℕ}

open Pencil

def Named (root g : Fin n → Fin n) (h : Fin n → Pile F) :=
  ∀ i, savedName (h i) (g i).val 0 = (root i).val

theorem Named.next (q : Named root r.top h) (d : Division r h h') :
    Named root r.child h' := by
  intro i
  by_cases u : r.hours i = 0
  · obtain ⟨x,v,_⟩ := drop_closed d _ u
    rw [x,v];exact q _
  obtain ⟨_,v,o,b⟩ := drop_open d _ u
  rw [v,← o,← q i,savedName,savedName,ite_eq_right b.ne]
  change (if 0 = (h i).2.1-1 then ((h i).2.2 ((h i).2.1-1)).2.1 else ((h i).2.2 0).2.1) = _
  split
  next e => rw [← e]
  rfl

def Sums (h : Fin n → Pile F) := ∀ i, Pile.Sums i.val (h i)
theorem Sums.next (q : Sums h) (d : Division r h h') : Sums h' := by
  intro i
  by_cases u : r.hours i = 0
  · rw [(drop_closed d _ u).2.1];exact q _
  rw [(drop_open d _ u).2.1];exact (q _).pop

structure Cruise (z : Cabinet F) (T R : ℕ) (S : Outline F n) (root : Fin n → Fin n)
    (J : Matrix (Fin n) (Fin n) F) (x₀ : Pencil F) (v : Grid F) (g : Fin n → Fin n)
    (p : Fin n → ℤ) (h : Fin n → Pile F) (K : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) (f₀ δ : Fin n → ℕ) : Prop where
  dims : x₀.dims = (Repair.printed z).1
  loaded : LoadedAt x₀ g (shade n z) p h f₀
  data : Rect x₀.cabinet v K
  roots : Roots root g (shade n z) p h K M
  cursor : Cursor z T g h f₀ δ
  deadlines : Deadlines T R h g (shade n z) f₀
  original : Uncut.change K M = J
  start : startPrices h g p = leafPrice n z
  names : Named root g h
  sums : Sums h
  spent : ∀ i, Repair.length (piles n z i) + f₀ i = Repair.length (h i) + T
  bridge : Bridge S (shade n z) T R x₀.saved (vectors n x₀) g p h K

def Arrived (z : Cabinet F) (T R : ℕ) (S : Outline F n) (root : Fin n → Fin n)
    (J : Matrix (Fin n) (Fin n) F) (w : Pencil F × Grid F) :=
  ∃ g p h K M f δ, Cruise z T R S root J w.1 w.2 g p h K M f δ

set_option maxHeartbeats 1000000 in
theorem Arrived.next (m : Arrived z T R S root J (x₀,v)) :
    Arrived z T (R+1) S root J (move T R (x₀,v)) := by
  obtain ⟨g,p,h,K,M,f,δ,q⟩ := m
  let c := shade n z
  let a := allowance T R f
  let b := phase R
  let r := nextLayer q.roots b a
  let h' := dropPile (scheduled h c b a) h g
  have d : Division r h h' := divide q.roots (scheduled_select h g c b a)
  obtain ⟨w,_,t⟩ := d.refine q.roots
  have m (i) : r.hours i ≤ f i := (bounded q.cursor q.roots R i).trans (min_le_left _ _)
  refine ⟨r.child,r.price,h',_,_,balance r f,progress r δ,
    q.dims,loaded_used q.loaded q.roots T R,?_,w,d.next_cursor q.cursor m,
    q.deadlines.next q.cursor q.roots,t.trans q.original,d.origin.trans q.start,q.names.next d,
    q.sums.next d,?_,advance q.loaded q.roots q.bridge q.cursor⟩
  · refine ⟨w.alt,?_,reads_pivot (loaded_capped q.loaded T R) q.roots q.data b⟩
    have u := w.graded
    change Graded _ (shade n x₀.cabinet) Bool.not
    have e : (Repair.printed x₀.cabinet).1 = (Repair.printed z).1 := q.dims
    rw [shade,e]
    exact u
  intro i
  have := d.length i
  have := q.spent i
  have := m i
  unfold balance
  omega

theorem route (q : (Repair.printed z).1.1 = n) (u : Proper n z)
    (b : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (m : Rect z v K) (a : Anchored root z) (f : Sums (piles n z)) (T R : ℕ) :
    Arrived z T R (initial n z K) root (Uncut.change K M) (descend T z v R) := by
  induction R with
  | zero =>
    exact ⟨_,_,_,_,_,_,_,rfl,Pencil.prepared q u T,m,b,Cursor.start u T,
      initial_deadlines _ _ _ _,rfl,rfl,fun i => by rw [← u];exact a i,
      f,fun _ => rfl,Bridge.start _ _ _ _ (initial n z K)⟩
  | succ R ih => exact Arrived.next ih

structure Dock (z : Cabinet F) (T : ℕ) (S : Outline F n) (root : Fin n → Fin n)
    (J : Matrix (Fin n) (Fin n) F) (x : Pencil F) (v : Grid F)
    (K : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  width : x.dims = (Repair.printed z).1
  typed : Proper n x.cabinet
  trees : Roots root (currentPin n x.cabinet) (shade n z) (evalAt n x.price)
    (piles n x.cabinet) K M
  physical : Uncut.change K M = J
  start : leafPrice n x.cabinet = leafPrice n z
  names : Anchored root x.cabinet
  sums : Sums (piles n x.cabinet)
  spent : ∀ i, Repair.length (piles n z i) ≤ Repair.length (piles n x.cabinet i) + T
  data : Rect x.cabinet v K
  curve : ∃ f δ, Cursor z T (currentPin n x.cabinet) (piles n x.cabinet) f δ ∧ reaches z T T δ
  resume : Bridge S (shade n z) T (6*T) x.saved (vectors n x)
    (currentPin n x.cabinet) (evalAt n x.price) (piles n x.cabinet) K

theorem Arrived.dock (w : Arrived z T (6*T) S root J (x₀,v)) :
    ∃ K M, Dock z T S root J x₀ v K M := by
  obtain ⟨g,p,h,K,M,f,δ,q⟩ := w
  have d := q.loaded
  have e : currentPin n x₀.cabinet = g := d.pin_eq
  have k : piles n x₀.cabinet = h := d.stack
  have m : evalAt n x₀.price = p := d.price
  refine ⟨_,_,q.dims,d.proper,?_,q.original,?_,?_,?_,?_,q.data,
    ⟨f,δ,?_,q.deadlines.done q.cursor q.roots⟩,?_⟩
  · rw [e,k,m];exact q.roots
  · change startPrices (piles n x₀.cabinet) (currentPin n x₀.cabinet) (evalAt n x₀.price) = _
    rw [e,k,m];exact q.start
  · intro i
    change savedName (piles n x₀.cabinet i) (x₀.pin i.val) 0 = _
    rw [k,d.pin];exact q.names i
  · rw [k];exact q.sums
  · intro i
    rw [k,← q.spent i];omega
  · rw [k,e];exact q.cursor
  · rw [k,e,m];exact q.bridge

end NR53.Repair.Actual.Middle.Veil
