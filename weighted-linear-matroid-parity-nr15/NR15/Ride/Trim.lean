import NR15.Ride.Base

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ride


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR53.Phase NR53.Substitute.Pool NR15.Boundary
variable {b a : Port.Book F} {K J Z : Selection t.pairs}

def trim (t : Stage F) (b : Port.Book F) : Port.Book F :=
  (b.1, (simplify t.rows b.1.2 (tree t b)).2, b.2.2)

local notation "A" => t.array.matrix
local notation "U" => shadow t b K
local notation "V₁" => shadow t (trim t b) K
local notation "S" => Snapshot.live (shadow t b K)
local notation "D" => Snapshot.dual (shadow t b K)

theorem folds (t : Stage F) (b : Port.Book F) (K : Selection t.pairs) :
    ∃ f, (shadow t (trim t b) K).dual = (shadow t b K).dual.fold f ∧
      (shadow t b K).dual.Respects (shadow t b K).live f ∧
      ((shadow t b K).dual.fold f).Simple (shadow t b K).live :=
  simplify_spec (tree t b) (masks (t:=t) (b:=b) (K:=K))

theorem prepared (p : Prepared A t.charge U) : Well t (trim t b) K := by
  obtain ⟨f,q,e,h⟩ := folds t b K
  refine ⟨⟨?_,?_,?_,(vertices ..).ge⟩,?_⟩
  · change Feasible _ _ _ _ _
    rw [q];exact e.feasible p.valid
  · rw [q]; exact e.coherent p.coherent
  · rw [q]; exact p.nested.folded _
  · rw [q]; exact h

theorem smaller (t : Stage F) (b : Port.Book F) (K : Selection t.pairs) :
    (shadow t (trim t b) K).vertices ≤ (shadow t b K).vertices := by
  obtain ⟨f,q,_,_⟩ := folds t b K
  rw [vertices,vertices,q]
  exact Nat.succ_le_succ (Prices.no_more _ _)

theorem action (p : Prepared A t.charge U) :
    Action A t.charge U V₁ Counts.zero := by
  obtain ⟨f,q,_,_⟩ := folds t b K
  have z : Action A t.charge U V₁ ⟨0,(U).live.card * 0,0,0,0⟩ := by
    apply Action.move (X:=U) (Y:=V₁) 0 0 (prepared p).prepared.valid rfl rfl rfl (smaller ..)
    · intro i _
      change (D).price i - (D).price i ≤ ((0:ℕ):ℤ)
      simp
    · change cost (D).price S - cost (D).price S + (V₁).dual.total - (D).total = _
      rw [q,Prices.fold_total]
      simp
    · simp
  simpa [Counts.zero] using z

theorem paid_trim (T : I → Stage F) (B : I → Port.Book F) :
    Paid F (fun i => Engine.packet (T i) (B i))
      (fun i => trim (T i) (B i)) (fun i => toll (T i)) := by
  have q := cover T
  have z := Paid.input (F:=F) (a:=fun i => Engine.packet (T i) (B i)) (T:=fun i => toll (T i))
  have a := z.fst.fst.fst
  have b := z.fst.snd
  have y : Paid F (fun i => Engine.packet (T i) (B i)) (fun i => ((T i).rows,(B i).1.2,tree (T i) (B i))) (fun i => toll (T i)) := a.fst.fst.pair (b.fst.snd.pair (z.fst.fst.snd.fst.pair b.snd.fst))
  have v := y.seq (paid_simplify (F:=F) (m:=fun i => (T i).rows) (w:=fun i => (B i).1.2)
    (t:=fun i => tree (T i) (B i)) q
    (fun i => by have := (T i).bounds; omega)
    (fun i => by change (T i).a.2.2.2.1 < _; have := (T i).bounds; omega))
  exact b.fst.pair (v.snd.pair b.snd.snd)


end NR15.Ride
