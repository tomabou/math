import Rank2.OnlineBatch.Program
import Rank2.OnlineBatch.DyeTable
import Rank2.Large.Tags

/-! Read the color choices once. Their two projections and the extra
empty class are shared throughout the trial. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {m n c : ℕ} {A : Wire}

@[macro_inline] def indexedReader {I J T : Type} [Fintype I]
    (d : Slots I J) (f : I → J → T) : Reader I T where
  read i := let r := d.val.read i; ⟨f i r.val,r.work+16,r.peak⟩
  work i := by
    have hu := (d.val.read_cost i).1
    have ht := d.property
    simp only [limit] at *
    omega
  peak i := (d.val.read_cost i).2

def extendReader {J : Type} (d : Reader (Fin n) J) (j : J) :
    Reader (Fin (n+1)) J where
  read := Fin.cases (.step j 16) d.read
  work i := by
    cases i using Fin.cases with
    | zero => simp only [Fin.cases_zero,Run.step,limit];omega
    | succ i =>
      rw [Fin.cases_succ]
      exact (d.work i).trans (Nat.mul_le_mul_right _ (limit_mono (by simp)))
  peak i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rw [Fin.cases_succ];exact d.peak i

theorem extend_view {J : Type} (d : Reader (Fin n) J) (j : J) :
    (extendReader d j).view = Fin.cases j d.view := by
  funext i
  cases i using Fin.cases <;> simp [extendReader,Reader.view,Run.step]

abbrev Choices (m n : ℕ) := Slots (Fin m) (Option (Fin n × Fin 2))

@[noinline, nospecialize] def label (T : Reader (Fin n) (Finset (Line m)))
    (e : Choices m n) (W : Finset (Fin m)) : Badge m (Fin (n+1)) :=
  ⟨W,⟨indexedReader e (fun i o => (i,(o.map Prod.snd).getD 0)),
    Reader.projected e (fun o => (o.map fun j => j.1.succ).getD 0)⟩,
    extendReader T ∅⟩

theorem label_view (T : Reader (Fin n) (Finset (Line m))) (e : Choices m n) (W : Finset (Fin m)) :
    (label T e W).logical = Large.Batch.record T.view (Slots.view id e) W := by
  unfold label Badge.logical Large.Batch.record
  rw [extend_view]
  rfl

@[noinline, nospecialize] def tags (T : Reader (Fin n) (Finset (Line m)))
    (hc : limit n+20 ≤ c := by decide) :
    EF' ((Flow.everyAll (fun i => Flow.scanAll (Large.Batch.present i))
      (fun _ => none)).runOn
        (.tab (A:=A) (fun j => PutMask.buildSet (T.view j))))
      (Slots.view id) c 15 := by
  have h : fee (Fin n) = 1 := rfl
  have h' : fee (Fin m) = 1 := rfl
  have hp : fee (Fin n × Fin 2)=3 := rfl
  have ht : fee (Line m)=3 := rfl
  have hl := limit_mono (show Fintype.card (Fin n) ≤ n by simp)
  refine EF'.runOn (a:=1+1+1+(1+1+1)+1) (b:=1+1) ?_ ?_
  · refine EF.everyConst (a:=1+fee (Fin n × Fin 2)+1) none ?_ (by omega)
    intro i
    refine EF.scanAll (a:=0) (fun j => ?_) (by omega)
    emit_ec
  refine EC.tab (a:=limit (Fintype.card (Fin n))+(fee (Line m)+1+1+1)+1) ?_ (by omega)
  exact fun i => T.useAt (p:=PutMask.buildSet) i (fun D => EC.buildSet D (by omega))

@[noinline, nospecialize] def tag (T : Reader (Fin n) (Finset (Line m)))
    (hc : limit n+limit m+20 ≤ c := by decide) :
    EF' (Large.Batch.tag (E:=A) T.view) Badge.logical c 21 := by
  have h : fee (Fin m)=1 := rfl
  have hl := limit_mono (show Fintype.card (Fin m) ≤ m by simp)
  rw [Large.Batch.tag]
  refine EF'.bind (a:=15) (b:=5) (tags T (by omega)) ?_
  intro e
  let a := EF.collectSet (p:=fun i => Large.Batch.usedTag (E:=A) (Slots.view id e i))
    (c:=c) (a:=limit (Fintype.card (Fin m))+0+1)
    (fun i => EC.pull (p:=Large.Batch.usedTag) (v:=id)
      e i (fun _ => by emit_ec)) (by omega)
  exact a.map (out:=Badge.logical) (f:=Large.Batch.record T.view (Slots.view id e))
    (label T e) (label_view T e)

end Rank2.Online.Batch
