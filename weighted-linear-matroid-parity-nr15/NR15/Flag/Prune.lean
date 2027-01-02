import NR15.Flag.OracleRun
import NR53.SimplifyCost

/-! Coalesce the dual after any real pivot or pure motion, preserving
the chart, the installed grid and the singleton masks. A local
maximum certificate is only needed for the next motion. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Prune
open NR53 NR53.Branched NR53.Phase NR53.Forest NR53.Substitute.Pool
open NR53.Snapshot Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Ordinary.Answer}

def tree (t : Digit.Stage F) (s : Digit.Frame F) :=
  simplify t.rows s.1.1.2 (Consent.tree t s)
def run (t : Digit.Stage F) (s : Digit.Frame F) : Digit.Frame F :=
  ((s.1.1,(tree t s).2,s.1.2.2),s.2)

local notation "A" => t.array.matrix
local notation "U" => t.read s
local notation "V" => t.read (run t s)
local notation "S" => Snapshot.live (t.read s)
local notation "D" => Snapshot.dual (t.read s)
local notation "W" => markedCost t.charge (Snapshot.marks (t.read s))

theorem folds (t : Digit.Stage F) (s : Digit.Frame F) :
    ∃ f, (t.read (run t s)).dual = (t.read s).dual.fold f ∧
      (t.read s).dual.Respects (t.read s).live f ∧
      ((t.read s).dual.fold f).Simple (t.read s).live :=
  simplify_spec (Consent.tree t s) (Consent.masks (t:=t) (s:=s))

theorem stored (a : Digit.Stored A t.charge U s) : Digit.Stored A t.charge V (run t s) :=
  ⟨rfl,a.full.same rfl,a.ordered,a.sides,a.tracks,a.rows,a.span⟩

theorem prepared (p : Prepared A t.charge U) : Prepared A t.charge V := by
  obtain ⟨f,q,e,_⟩ := folds t s
  refine ⟨?_,?_,?_,(Consent.vertices ..).ge⟩
  · change Feasible _ _ _ _ _
    rw [q];exact e.feasible p.valid
  · rw [q]; exact e.coherent p.coherent
  · rw [q]; exact p.nested.folded _

theorem simple (t : Digit.Stage F) (s : Digit.Frame F) :
    (t.read (run t s)).dual.Simple (t.read (run t s)).live := by
  obtain ⟨_,q,_,e⟩ := folds t s
  rw [q]
  exact e

theorem ready (p : Prepared A t.charge U) (e : Exhausted A W D (U).chosen S) :
    Snapshot.Ready A t.charge V := by
  obtain ⟨f,q,_,_⟩ := folds t s
  refine ⟨prepared p,Consent.vertices ..,Prune.simple t s,?_⟩
  rw [q]
  exact Prices.fold_exhausted f e

theorem smaller (t : Digit.Stage F) (s : Digit.Frame F) :
    (t.read (run t s)).vertices ≤ (t.read s).vertices := by
  obtain ⟨f,q,_,_⟩ := folds t s
  rw [Consent.vertices,Consent.vertices,q]
  exact Nat.succ_le_succ (Prices.no_more _ _)

theorem action (p : Prepared A t.charge U) :
    Action A t.charge U V Counts.zero := by
  obtain ⟨f,q,_,_⟩ := folds t s
  have z : Action A t.charge U V ⟨0,(U).live.card * 0,0,0,0⟩ := by
    apply Action.move (X:=U) (Y:=V) 0 0 (prepared p).valid rfl rfl rfl (smaller ..)
    · intro i _
      change (D).price i - (D).price i ≤ ((0:ℕ):ℤ)
      simp
    · change cost (D).price S - cost (D).price S + (V).dual.total - (D).total = _
      rw [q,Prices.fold_total]
      simp
    · simp
  simpa [Counts.zero] using z

theorem pending (p : Prepared A t.charge U) (q : (D).Simple S) (e : 0 < (S).card) :
    Tail.pending U ≤ 3*(S).card := by
  have h := p.valid.basis.2
  have k := t.full.2
  rw [card_empty] at k
  have parity (u v w d : ℕ) (a : 2*u+v=d) (b : 2*w+0=d) : v%2=0 := by omega
  obtain ⟨G,g⟩ := Forest.layout t.rows (Consent.tree t s) S p.nested p.valid.odd q
    (parity _ _ _ _ h k) e
  have j : (U).vertices ≤ 2*(S).card := g.reduced.vertices.2
  unfold Tail.pending
  omega

theorem after (a : Renew.Allowed t s u) (p : Prepared A t.charge U) :
    Prepared A t.charge (t.read (Renew.turn t s u)) :=
  ⟨p.valid.exchange a.changes,p.coherent.restrict a.changes.sub,p.nested,p.enough⟩

def price (t : Digit.Stage F) := ((2*t.rows:ℕ):ℝ)*((2*t.rows:ℕ):ℝ)
theorem paid (T : I → Digit.Stage F) (X : I → Digit.Frame F) :
    Paid F (fun i => (T i).record (X i))
      (fun i => Digit.bare (run (T i) (X i))) (fun i => price (T i)) := by
  have q : Square (fun i => 2*(T i).rows) (fun i => price (T i)) :=
    ⟨fun i => Nat.mul_pos (by decide) (T i).bounds.2.1,fun _ => le_rfl⟩
  have v := Paid.input (F:=F) (a:=fun i => (T i).record (X i)) (T:=fun i => price (T i))
  have d := v.snd.fst
  have b : Paid F (fun i => (T i).record (X i))
      (fun i => ((T i).rows,(X i).1.1.2,Consent.tree (T i) (X i))) (fun i => price (T i)) :=
    v.fst.fst.fst.fst.pair (d.fst.snd.pair (v.fst.snd.fst.pair d.snd.fst))
  have y := b.seq (paid_simplify q
    (fun i => by have := (T i).bounds; omega) (fun i => (T i).bounds.2.2.2.2.2))
  exact (d.fst.pair (y.snd.pair d.snd.snd)).pair v.snd.snd

end NR15.Flag.Prune

