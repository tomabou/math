import Rank2.OnlineBatch.Measure
import Rank2.Large.KeyRead

/-! The two-key directory is built by a traversal of numbered labels.
The bit scan uses a runtime upper bound for the bucket count. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing Numbered
variable {X U : Type} {A : Wire} [Fintype X] [Address X] [Numbered X] [Listing X]
    [Fintype U] [Address U] [Listing U] [DecidableEq U] {l c : ℕ}

omit [Address X] [Fintype X] [Address U] [Listing U] [Listing X] in
theorem setup_time (k : Keys X U l) (xs : List X) :
    AtLeast (k.setup (W:=A) xs) xs.length := by
  induction xs with
  | nil => exact AtLeast.none _
  | cons x xs ih =>
    intro K _ _ h d
    have ht := ih h d
    simp only [Keys.setup,Code.run,Run.bind_work,Run.step,List.length_cons]
    omega

@[macro_inline] def setup (k : Keys X U l) (xs : List X)
    (hc : 2*fee U+8 ≤ c := by decide) :
    EC (k.setup (W:=A) xs) c (2*fee U+2) :=
  descendList (P:=fun ys => EC (k.setup (W:=A) ys) c (2*fee U+2))
    (fun _ => by
      rw [Keys.setup]
      exact (EC.tab (a:=0) (fun _ => EC.number _ (by omega))
        (by simp only [Auto.feeProd];omega)).mono le_rfl (by simp only [Auto.feeProd];omega))
    (fun x _ next => by
      rw [Keys.setup]
      exact (EC.write (next ()) (EC.addr (k.key false x,k.key true x) (by omega))
        (EC.number _ (by omega)) (by omega)).mono le_rfl (Nat.zero_le _))
    xs

@[noinline, nospecialize] def directory (k : Keys X U l)
    (hc : fee X+2*fee U+8 ≤ c := by decide) :
    EC (k.directory (W:=A)) c (2*fee U+2+fee X+1) := by
  refine EC.mono (c:=c-fee X+fee X) ?_ (by omega) le_rfl
  refine EC.enumerate (I:=X) ?_ ?_
  · intro xs h
    rw [Keys.directory,← h]
    exact setup _ _ (by omega)
  rw [Keys.directory,← Finset.card_univ,← length_ordered]
  exact setup_time _ _

@[noinline, nospecialize] def lookup [Numbered U] (i j : Option U)
    (hc : 4 ≤ c := by decide) :
    EF (Keys.lookup X U i j) c 12 := by
  rcases i with _|i
  · simp only [Keys.lookup];exact (EF.ret _).mono le_rfl (by omega)
  rcases j with _|j
  · simp only [Keys.lookup];exact (EF.ret _).mono le_rfl (by omega)
  rw [Keys.lookup,← size_card (I:=U)]
  refine EF'.mono (a:=0+1+3+1+1+2+1+(0+1)+1) ?_ le_rfl (by omega)
  exact EF'.bind (view:=id) (a:=0+1+3+1+1+2+1) (b:=0+1)
    ((EF.readBits _ _ (by omega)).runOn (EC.atIdx EC.arg (i,j) (by omega)))
    (fun n => EF.note (EC.addr (name X n) (by omega)) (name X n))

end Rank2.Online.Batch
