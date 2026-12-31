import Rank2.Large.Coverage

/-! Individual requests in a batch. The larger panels are accessed
through references and are not rebuilt for each request. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Run Code Bank LevelKernels

variable {d m a b h l s f v : ℕ} {I J K O B T : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype O] [Online.Address O] [Fintype B] [Online.Address B] [Fintype T] [Online.Address T]
  [DecidableEq B] [DecidableEq I] [DecidableEq J]
  {g : Gauge K} {z : Fin d → K} {p : Zones (Fin m)} {e : Epoch m J K}
  {α : Site m I J} {x : Snapshot α K} {D : Finset (Fin m)}
  {E : Finset (Line m)} {U : Finset J} {P Z : Matrix (Line m) (Line m) K}
  {L : Matrix O (Line m) K} {u : LevelKernels d m a s T}
  {y : Shelf B T K m s} {S : B → Finset T} {R : Matrix (Line m) T K}

structure Prepared (u : LevelKernels d m a s T) (p : Zones (Fin m)) (e : Epoch m J K)
    (x : Snapshot α K) (D : Finset (Fin m)) (E : Finset (Line m)) (U : Finset J)
    (P Z : Matrix (Line m) (Line m) K) (L : Matrix O (Line m) K) (g : Gauge K)
    (f h l v : ℕ) : Prop where
  test : Survey a p e x.center Z L
  rhs : e.rhs = x.right
  exact : Coverage p x (covered p D) E U P Z
  bounded : Bounded x (covered p D) E U P g h
  left : Small g l L
  two : 2 ≤ l
  small : l ≤ h
  short : Scheme.freshBound u.n l ≤ v
  size : Fintype.card (U ⊕ E) ≤ u.wide
  rows : Fintype.card O ≤ f
  batch : Fintype.card (covered p D) ≤ u.wide

abbrev Queue (d m s : ℕ) (B T O : Type) (A : Finset (Line m))
    (E : Finset (Line m)) (U : Finset J) :=
  Both (Layer B T m s) (Both (BatchInput d O A E U) (PutMask.Map (Fin m)))

def dispatch (u : LevelKernels d m a s T) (p : Zones (Fin m))
    (D : Finset (Fin m)) (E : Finset (Line m)) (U : Finset J) (O : Type) [Fintype O] [Online.Address O]
    (A : Finset (Line m)) (i : D) (J₀ : Labels B m) :
    Flow (Queue d m s B T O A E U) (Queue d m s B T O A E U)
      (Labels B m × Option O) :=
  (u.process i.val (p.group i.val) O (U ⊕ E) J₀).withData
    (.pair .fst (.pair (.seq (.seq .snd .fst) (localCode (p.group i.val) A)) (.seq .snd .snd)))
    fun _ => .pair .snd (.seq .fst .snd)

def requestCost (u : LevelKernels d m a s T) (f k : ℕ) :=
  readCost f u.n u.wide + u.groupCost f k

def requestPeak (u : LevelKernels d m a s T) (b h v : ℕ) := max 2 (u.groupPeak b h v)

set_option maxHeartbeats 550000 in

omit [Online.Address I] [Online.Address T] in
theorem dispatch_ok (hs : Reach.Structure) (hr : u.Ready g b v z R)
    (hp : Prepared u p e x D E U P Z L g f h l v)
    (hy : y.Ready g u.N v R p S) (hy' : Recorded e y.V) (i : D) :
    ∃ y' : Shelf B T K m s, ∃ o,
      y.Grows y' ∧ y'.Ready g u.N v R p S ∧ Recorded e y'.V ∧ Checked p e x.center Z L y'.V i.val o ∧
      Flow.Holds (dispatch u p D E U O (covered p D) i y.J) (height g)
        (y.tape,x.input L z (covered p D) E U P,PutMask.bits p.active)
        (y'.tape,x.input L z (covered p D) E U P,PutMask.bits p.active)
        (y'.J,o) (requestCost u f (Fintype.card B) + Shelf.tally u.N u.t a S S y y')
        (requestPeak u b h v) := by
  have ha := hp.test.valid
  have hc := hp.exact.sources ha (ha.closed i.val) (covered_mem p i) hp.rhs hp.test.prior
  obtain ⟨F,hF⟩ := hp.exact.chart
  obtain ⟨h₁,h₂⟩ := hp.bounded.local_small hF hp.exact.split ha (ha.closed i.val)
    (covered_mem p i) (hp.two.trans hp.small)
  have hl : Small g l (L*(axis K (p.group i.val))ᵀ) := by
    rw [mul_axis]; exact hp.left.submatrix _ _
  obtain ⟨y',o,hg,hy₁,hy₂,ht,hw⟩ := LevelKernels.process_ok hs hr hp.test hy hy' rfl hc
    hl h₁ h₂ hp.two hp.small hp.short hp.size hp.rows
  let c := x.input L z (covered p D) E U P
  have hv := localCode_ok x g L z hF hp.exact.split ha (ha.closed i.val) (covered_mem p i)
    hp.rows (line_bound ha u.hi i.val) hp.size hp.batch
  have hm : Meets ((Code.fst : Code (Queue d m s B T O (covered p D) E U) _).run (height g)
      (y.tape,c,PutMask.bits p.active)) y.tape 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hn : Meets ((Code.seq .snd .fst : Code (Queue d m s B T O (covered p D) E U) _).run (height g)
      (y.tape,c,PutMask.bits p.active)) c 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hj : Meets ((Code.seq .snd .snd : Code (Queue d m s B T O (covered p D) E U) _).run (height g)
      (y.tape,c,PutMask.bits p.active)) (PutMask.bits p.active) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hx := hw.withData (g := fun _ => .pair .snd (.seq .fst .snd))
    (pair_meets hm (pair_meets (seq_meets hn hv) hj))
    (z := (y'.tape,c,PutMask.bits p.active)) (k := 0) (c := 0) ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨y',o,hg,hy₁,hy₂,ht,hx.weaken (by unfold requestCost; omega)
    (by unfold requestPeak; omega)⟩

end Rank2.Large.Site
