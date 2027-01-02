import NR53.TieLabMidObserveAll
import NR53.RibbonRoot
import NR53.RapidSource
import NR53.RapidTicket
import NR53.RibbonSource

/-! The parent-choice rule restricts to all the children of an opened layer. -/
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
variable {S : Outline F n} {f₀ : Fin n → ℕ}
open Phys.Bands Branched.Rescan
variable {δ δ' : Fin n → ℕ} {x₀ x₁ : Pencil F}

def PriorOrder (c : Fin n → Bool) (g : Fin n → Fin n) (h : Fin n → Pile F) :=
  ∀ i, g i = i → Bands.Tree c h {k | g k = i} i

theorem Division.ordered (d₀ : Division r h h') (a : PriorOrder c r.top h) :
    PriorOrder c r.child h' := by
  intro i f
  rcases d₀.rule _ (r.anchored i) with t|⟨_,_,_,t⟩
  · have u : r.top i = i := (t.center rfl f).symm
    rw [u] at t
    rw [t.cell u]
    exact (a i u).change (fun k e => .inl (by rw [t.pile _ e]))
  rw [t.cell rfl f]
  have q := t.center rfl f
  have l₀ := a (r.top i) (r.anchored i)
  exact (l₀.at_child t.branch.points t.branch.info q).1.change
    (fun k u => .inr (t.popped (t.branch.info.subset _ q u)))

structure Books (z : Cabinet F) (g : Fin n → Fin n) (h : Fin n → Pile F) : Prop where
  order : PriorOrder (shade n z) g h
  sums : ∀ i, Pile.Sums i.val (h i)
  depth : ∀ i, (h i).2.1 ≤ (z.2 i.val).2.1
  leads : ∀ i, Pile.leads (h i) i.val (g i).val ≤
    Pile.leads (z.2 i.val) i.val (currentPin n z i).val
  tokens : ∀ i, Pile.tokens (h i) i.val (g i).val ≤
    Pile.tokens (z.2 i.val) i.val (currentPin n z i).val

/-! The exact number of heads and the compressed reader credits both decrease on opening. -/
theorem Books.advance (w : Books z r.top h) (d : Division r h h') :
    Books z r.child h' := by
  have b (i : Fin n) :
      Pile.Sums i.val (h' i) ∧ (h' i).2.1 ≤ (h i).2.1 ∧
      Pile.leads (h' i) i.val (r.child i).val ≤ Pile.leads (h i) i.val (r.top i).val ∧
      Pile.tokens (h' i) i.val (r.child i).val ≤ Pile.tokens (h i) i.val (r.top i).val := by
    rcases d.rule _ (r.anchored i) with t|⟨_,_,_,t⟩
    · rw [t.pile i rfl,t.child i rfl]
      exact ⟨w.sums _,le_rfl,le_rfl,le_rfl⟩
    rw [t.pile i rfl,t.child i rfl,← t.branch.points.head i rfl]
    exact ⟨(w.sums _).pop,Nat.sub_le _ _,Pile.leads_down _ _ _,
      (Pile.tokens_pop (t.branch.points.exists_at i rfl) _ _).1⟩
  exact ⟨d.ordered w.order,fun i => (b i).1,fun i => (b i).2.1.trans (w.depth i),
    fun i => (b i).2.2.1.trans (w.leads i),fun i => (b i).2.2.2.trans (w.tokens i)⟩

def Buffered (z : Cabinet F) (root : Fin n → Fin n) (x : Pencil F) :=
  ∃ g p h f K M, Pencil.LoadedAt x g (shade n z) p h f ∧
    Roots root g (shade n z) p h K M ∧ Books z g h

theorem Buffered.next (a : Buffered z root x₀) (b : Bool) (R : ℕ) :
    Buffered z root (x₀.take b R) := by
  obtain ⟨g,p,h,f,K,M,u,v,w⟩ := a
  let r := nextLayer v b f
  let h' := dropPile (scheduled h (shade n z) b f) h g
  have y : Division r h h' := divide v (scheduled_select h g (shade n z) b f)
  obtain ⟨v',_,_⟩ := y.refine v
  exact ⟨_,_,_,_,_,_,u.next v b R,v',w.advance y⟩

/-! Every cut of the supplied machine maintains a reader whose credits fit the initial budget. -/
theorem book_pass (q : (Repair.printed z).1.1 = n) (u : Proper n z)
    (b : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (ord : Bands.Ordered n z) (s : ∀ i : Fin n, Pile.Sums i.val (z.2 i.val))
    (T R : ℕ) : Buffered z root (Pencil.passes z T R) := by
  induction R with
  | zero =>
    refine ⟨_,_,_,_,_,_,Pencil.prepared q u T,b,?_,s,fun _ => le_rfl,
      fun _ => le_rfl,fun _ => le_rfl⟩
    intro i e
    have t := ord i
    rw [e] at t
    exact t
  | succ k ih =>
    exact (ih.next false (2*k)).next true (2*k+1)

theorem Buffered.books (a : Buffered z root x₀) :
    Books z (currentPin n x₀.cabinet) (piles n x₀.cabinet) := by
  obtain ⟨g,p,h,f,K,M,u,_,w⟩ := a
  change Books z (Pencil.head n x₀) (Pencil.heap n x₀)
  rwa [u.pin_eq,u.stack]

/-! Bound the actual extraction by both of its original credit counts. -/
section
open Phys.Reader

def deposit (z : Cabinet F) : Branched.Depot F := ((z.1.1.1,fun _ => 0),z.2)

theorem Books.charge (w : Books z (currentPin n z') (piles n z'))
    (a : Proper n z) (b : Proper n z')
    (u : (Repair.printed z).1.1 = n) (v : (Repair.printed z').1.1 = n) :
    Collect.Rapid.units n (Roll.layer z') ≤ Collect.Rapid.units n (Roll.layer z) := by
  have y : Roll.depth (Roll.layer z') ≤ Roll.depth (Roll.layer z) := by
    change totalN (Repair.printed z').1.1 (fun i => (z'.2 i).2.1) ≤
      totalN (Repair.printed z).1.1 (fun i => (z.2 i).2.1)
    rw [v,u]
    exact sum_le_sum (fun i _ => w.depth i)
  apply min_le_min
  · apply sum_le_sum
    intro i _
    change Pile.leads _ _ ((Repair.printed z').2.1 i.val) ≤
      Pile.leads _ _ ((Repair.printed z).2.1 i.val)
    rw [a i,b i]
    exact w.leads i
  apply Nat.mul_le_mul _ (logFactor_mono y)
  apply sum_le_sum
  intro i _
  change Pile.tokens _ _ ((Repair.printed z').2.1 i.val) ≤
    Pile.tokens _ _ ((Repair.printed z).2.1 i.val)
  rw [a i,b i]
  exact w.tokens i

/-! The ordered cut admits the ordinary compressed reader and has the prescribed postorder. -/
theorem Books.ready (w : Books z (currentPin n z') (piles n z'))
    (v : (Repair.printed z').1.1 = n) (e : Proper n z')
    (b : Roots root (currentPin n z') (shade n z') (evalAt n z'.1.1.1.2)
      (piles n z') K M)
    (t : Separate L (currentPin n z') (piles n z')) :
    Branched.runsReady (deposit z') ∧
      Branched.Organized (shade n z) (Collect.extract (Roll.layer z')) := by
  obtain ⟨P,m⟩ := b.shelfFamily
  constructor
  · change Collect.Rapid.Good (Repair.printed z').1.1 (Roll.layer z')
    rw [v]
    exact Branched.live_shelves (T:=P) b.view b.valid t.closed t.flat (shown v e)
      (fun _ x => m _ x.2) w.sums
  exact ⟨_,Collect.trace (T:=P) b.valid t.closed t.flat b.fixed (shown v e)
    (fun _ x => m _ x.2) (fun _ x => w.order _ x.2)⟩

theorem same_shade (y : (Repair.printed z').1 = (Repair.printed z).1) :
    shade n z' = shade n z := by
  rw [shade,shade,y]

theorem same_width (y : (Repair.printed z').1 = (Repair.printed z).1)
    (u : (Repair.printed z).1.1 = n) : (Repair.printed z').1.1 = n := by
  rw [y,u]

/-! Opening selected vertices never increases the time bound of the compressed reader. -/
theorem Books.tickets (w : Books z (currentPin n z') (piles n z'))
    (a : Proper n z) (b : Proper n z')
    (u : (Repair.printed z).1.1 = n) (v : (Repair.printed z').1.1 = n)
    (s : Branched.runsReady (deposit z)) (t : Branched.runsReady (deposit z')) :
    Branched.tickets (deposit z') ≤ Branched.tickets (deposit z) := by
  rw [Branched.ticket_value t,Branched.ticket_value s]
  change Collect.Rapid.units (Repair.printed z').1.1 (Roll.layer z') ≤
    Collect.Rapid.units (Repair.printed z).1.1 (Roll.layer z)
  rw [v,u]
  exact w.charge a b u v

end

end NR53.Repair.Actual.Middle
