import NR15.Tier.TuAscent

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

variable {r : Layer F n} {e : Segment} {τ : Account n} {k₀ : ℕ}
open NR15.Watch
open Pencil

variable {y₀ : Atlas F} {ξ ξ' : ℕ → Fin n → F} {book book' : Mem Segment}

structure LowerBook (z : Cabinet F) (g : Fin n → Fin n) (h : Fin n → Pile F) : Prop where
  order : LayerOrder (shade n z) g h
  depth : ∀ i : Fin n, (h i).2.1 ≤ (piles n z i).2.1
  runs : ∀ i : Fin n, Pile.streaks (h i) i.val (g i).val ≤
    Pile.streaks (piles n z i) i.val (currentPin n z i).val

theorem LowerBook.start (m : Layered n z) :
    LowerBook z (currentPin n z) (piles n z) := by
  refine ⟨?_,fun _ => le_rfl,fun _ => le_rfl⟩
  intro i e
  have t := m i
  rw [e] at t
  exact t

theorem LowerBook.advance (w : LowerBook z r.top h) (d : Division r h h') :
    LowerBook z r.child h' := by
  have b (i : Fin n) : (h' i).2.1 ≤ (h i).2.1 ∧
      Pile.streaks (h' i) i.val (r.child i).val ≤ Pile.streaks (h i) i.val (r.top i).val := by
    rcases d.rule _ (r.anchored i) with t|⟨_,_,_,t⟩
    · rw [t.pile i rfl,t.child i rfl]
      exact ⟨le_rfl,le_rfl⟩
    rw [t.pile i rfl,t.child i rfl,← t.branch.points.head i rfl]
    exact ⟨Nat.sub_le _ _,Pile.runs_down _ _ _⟩
  exact ⟨order_after d w.order,fun i => (b i).1.trans (w.depth i),
    fun i => (b i).2.trans (w.runs i)⟩

theorem LowerBook.shorter (w : LowerBook z (currentPin n z') (piles n z'))
    (a : Proper n z) (b : Proper n z') (m : Release.Usage n k₀ z) : Release.Usage n k₀ z' := by
  refine ⟨fun i => (w.depth i).trans (m.depth i),le_trans (Finset.sum_le_sum ?_) m.runs⟩
  intro i _
  change Pile.streaks (piles n z' i) i.val ((Repair.printed z').2.1 i.val) ≤
    Pile.streaks (piles n z i) i.val ((Repair.printed z).2.1 i.val)
  rw [a,b]
  exact w.runs i

structure Longer (z : Cabinet F) (T R : ℕ) (S : Outline F n) (root : Fin n → Fin n)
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
  book : LowerBook z g h
  bridge : Via S (shade n z) T R x₀.saved (vectors n x₀) g p h K

def Guided (z : Cabinet F) (T R : ℕ) (S : Outline F n) (root : Fin n → Fin n)
    (J : Matrix (Fin n) (Fin n) F) (w : Pencil F × Grid F) :=
  ∃ g p h K M f δ, Longer z T R S root J w.1 w.2 g p h K M f δ

set_option maxHeartbeats 1000000 in
theorem Guided.next (m : Guided z T R S root J (x₀,v)) :
    Guided z T (R+1) S root J (move T R (x₀,v)) := by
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
    q.sums.next d,?_,q.book.advance d,advance_more q.loaded q.roots q.bridge q.cursor⟩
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

theorem route_more (q : (Repair.printed z).1.1 = n) (u : Proper n z)
    (b : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (m : Rect z v K) (a : Anchored root z) (f : Sums (piles n z)) (t : Layered n z) (T R : ℕ) :
    Guided z T R (initial n z K) root (Uncut.change K M) (descend T z v R) := by
  induction R with
  | zero =>
    exact ⟨_,_,_,_,_,_,_,rfl,Pencil.prepared q u T,m,b,Cursor.start u T,
      initial_deadlines _ _ _ _,rfl,rfl,fun i => by rw [← u];exact a i,
      f,fun _ => rfl,LowerBook.start t,Via.start _ _ _ _ (initial n z K)⟩
  | succ R ih => exact Guided.next ih


structure Arrival (z : Cabinet F) (T : ℕ) (S : Outline F n) (root : Fin n → Fin n)
    (J : Matrix (Fin n) (Fin n) F) (x₀ : Pencil F) (v : Grid F)
    (K : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop extends
    Dock z T S root J x₀ v K M where
  book : LowerBook z (currentPin n x₀.cabinet) (piles n x₀.cabinet)
  via : Via S (shade n z) T (6*T) x₀.saved (vectors n x₀)
    (currentPin n x₀.cabinet) (evalAt n x₀.price) (piles n x₀.cabinet) K

theorem Guided.dock (w : Guided z T (6*T) S root J (x₀,v)) :
    ∃ K M, Arrival z T S root J x₀ v K M := by
  obtain ⟨g,p,h,K,M,f,δ,q⟩ := w
  have d := q.loaded
  have e : currentPin n x₀.cabinet = g := d.pin_eq
  have k : piles n x₀.cabinet = h := d.stack
  have m : evalAt n x₀.price = p := d.price
  refine ⟨_,_,⟨q.dims,d.proper,?_,q.original,?_,?_,?_,?_,q.data,
    ⟨f,δ,?_,q.deadlines.done q.cursor q.roots⟩,?_⟩,?_,?_⟩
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
  · rw [k,e,m];exact q.bridge.bridge
  · rw [k,e];exact q.book
  · rw [k,e,m];exact q.bridge

theorem Arrival.layered (w : Arrival z T S root J x₀ v K M) :
    Layered n x₀.cabinet := by
  intro i
  have o := w.book.order _ (w.trees.fixed i)
  have e : shade n z = shade n x₀.cabinet := by
    unfold shade
    rw [show (Repair.printed x₀.cabinet).1 = (Repair.printed z).1 from w.width]
  rw [e] at o
  exact o

end NR53.Repair.Actual.Middle.Veil
