import NR15.Bar.Tall
import NR15.Bar.Entry
import NR53.TieLabMidChallengeResult
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bar

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]
variable {out : Raise.Done F} {z' : Cabinet F} {u' : Bank.Old F n}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ν₀ : Reprice.Task (Ordinary.Name p S) n}
  {V : Grid F}
open NR53.Phys.Uncut NR53.Phys.Uncut.Timeline.Track
variable {solver : Sparse.Input F → Sparse.Stage F}
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR53.Branched.Rescan.Period
open NR53.Phys.Bands NR53.Phys.Reader.Collect
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
variable {d₀ : ℕ} {a₀ : Fin n → Fin n} {Z : Mem Bool} {b₁ : Bank.New F n}

/-- Inputs to the same reader at either end of a repair. -/
structure File (τ : Reprice.Task (Ordinary.Name p S) n)
    (z : Cabinet F) (x : Tableau F) (d : ℕ) : Prop where
  width : (Repair.printed z).1.1 = n
  rows : (Repair.printed z).1.2 = d
  high : d ≤ n
  proper : Proper n z
  forest : ∃ K M, Roots (Recording.label τ) (currentPin n z) (shade n z)
    (evalAt n z.1.1.1.2) (piles n z) K M ∧ readable n x = Uncut.change K M
  ordered : Ordered n z
  separate : Separate (Restart.realm τ) (currentPin n z) (piles n z)
  reader : ReaderReady n z (prior n z x).1 (prior n z x).2
  shape : ReadShape n d z x
  twin : Branched.Twin (Branched.layout τ) (shades n x)
  leaf : leafValues n x = leafPrice n z
  side : readColors n x = shade n z

theorem received (b : Receipt τ A w L J l v d k z x)
    (s : ReaderReady n z (prior n z x).1 (prior n z x).2) : File τ z x d := by
  obtain ⟨K,M,h,q,_⟩ := b.table
  exact ⟨congrArg Prod.fst b.width,congrArg Prod.snd b.width,b.bound,b.typed,
    ⟨K,M,h,q⟩,b.measured.order,b.separate,s,b.readShape,b.twin,b.leaf,b.aligned_colors⟩

theorem File.trace (e : File τ z x d) (a : Holds A w L J S (Branched.layout τ) d v l x) :
    Reduce.Peel.Trace n (slips z) (prior n z x).2 := by
  obtain ⟨_,_,h,q⟩ := e.forest
  obtain ⟨α,g⟩ := detach e.width e.proper h e.separate e.leaf e.side q
  exact (Middle.strip g a e.twin).2.2.2.1

theorem File.stature (e : File τ z x d)
    (u : Meter.tall (Root.High.weight N R d b) H (Ridge.deck n z))
    (k : 0 < N) :
    Stature n (colors n x.1.2.1) (2*(b+1)) H (slips z) := by
  obtain ⟨_,_,h,_⟩ := e.forest
  have f : Level.count z = d := e.rows
  refine height e.width e.proper (f.le.trans e.high) e.ordered h e.separate
    (by rw [f]) u k ?_
  intro i
  have a := congrFun e.side i
  rw [row_bits] at a
  change readColors n x i = true ↔ _
  rw [a]
  exact decide_eq_true_iff


end NR15.Bar
