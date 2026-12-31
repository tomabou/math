import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.DyeEdge
import Rank2.OnlineBatch.DyeInsert
import Rank2.Large.Colour

/-! A single pivot and a charged pass along an augmenting path. The
physical counter is increased using a separate measured length traversal. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Dye
open Large Paint Listing
variable {I E : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype E] [Address E] [Listing E] [DecidableEq E] [Numbered E]
    {n s c k : ℕ} {W : Wire}

variable {u : Engine n I E s}

@[noinline, nospecialize] def factors (s : ℕ) (j : Slot n I) (x : E)
    (hc : fee I+fee E+16 ≤ c := by decide) :
    EC (Paint.factors s j x) c (fee I+fee E+5) := by
  have h : fee (Slot n I)=1+fee I+1 := rfl
  refine EC.mono (a:=fee (Slot n I)+1+(fee E+1)+1) ?_ le_rfl (by omega)
  refine EC.pair (a:=fee (Slot n I)+1) (b:=fee E+1)
    (EC.tab (a:=0) (fun i => ?_) (by omega))
    (EC.tab (a:=0) (fun y => cacheEntry s j y (by omega)) (by omega))
  exact EC.cond (EC.matchKey i.1 j.1 (by omega))
    (fun _ => EC.divide
      (EC.sub (EC.unitEntry i j (by omega)) (cacheEntry s i x (by omega)) (by omega))
      (cacheEntry s j x (by omega)) (by omega))
    (fun _ => EC.lit false (by omega)) (by omega)

@[macro_inline] def turnRaw (e : EC u k 0) (r : ℕ) (j : Slot n I) (x : E)
    (hc : k+2*fee I+fee E+68 ≤ c := by decide) :
    EC (Paint.turn u r j x) c (fee I+fee E+8) := by
  have h : fee (Slot n I) = 1+fee I+1 := rfl
  exact (factors s j x (c:=c) (by omega)).keep
    (cacheAppend (e.mono (by omega : k ≤ c) le_rfl) r (by omega))

set_option maxHeartbeats 215000 in
@[noinline, nospecialize] def turnExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Engine n I E s))
    (e : EC guarded.spec k 0) (r : ℕ) (j : Slot n I) (x : E)
    (hc : k+2*fee I+fee E+68 ≤ c)
    (height : K → ℕ) (data : Storage (Paint.Book n I E s) K) :=
  (turnRaw e r j x hc).run height data

@[noinline, nospecialize] def turnJob (guarded : Guard (Engine n I E s))
    (e : EC guarded.spec k 0) (r : ℕ) (j : Slot n I) (x : E)
    (hc : k+2*fee I+fee E+68 ≤ c) :
    EC (Paint.turn guarded.spec r j x) c (fee I+fee E+8) :=
  { run := fun height data => turnExec guarded e r j x hc height data
    ok := (turnRaw e r j x hc).ok
    same := (turnRaw e r j x hc).same }

@[macro_inline] def turn (e : EC u k 0) (r : ℕ) (j : Slot n I) (x : E)
    (hc : k+2*fee I+fee E+68 ≤ c := by decide) :
    EC (Paint.turn u r j x) c (fee I+fee E+8) :=
  Guard.call (P:=fun g : Engine n I E s =>
      EC g k 0 → EC (Paint.turn g r j x) c (fee I+fee E+8))
    (fun g e => turnJob g e r j x hc)
    (u) e

omit [Listing E] [Listing I] [Numbered E] [DecidableEq I] [Address E] [DecidableEq E] in
theorem turn_paid (u : Engine n I E s) (r : ℕ) (j : Slot n I) (x : E) :
    AtLeast (Paint.turn u r j x) 1 := by
  rw [Paint.turn,Paint.factors]
  exact AtLeast.weaken (AtLeast.keep
    (AtLeast.pair (AtLeast.none _) (AtLeast.tab _)) (AtLeast.none _))
    (by have := Fintype.card_pos_iff.mpr (Nonempty.intro x);omega)

omit [Listing E] [Listing I] [Numbered E] [DecidableEq I] [Address E] [DecidableEq E] in
theorem walk_paid (u : Engine n I E s) (r : ℕ) (v : Route n I E) :
    AtLeast (Paint.walk u r v) v.length := by
  induction v generalizing r with
  | nil => exact AtLeast.none _
  | cons b v ih =>
    rcases b with ⟨x,j⟩
    rw [Paint.walk,List.length_cons,Nat.add_comm v.length]
    exact AtLeast.seq (turn_paid _ _ _ _) (ih _)

@[macro_inline] def walk (e : EC u k 0) (r : ℕ) (v : Route n I E)
    (hc : k+3*fee I+2*fee E+77 ≤ c := by decide) :
    EC (Paint.walk u r v) c 1 := by
  refine descendList (P:=fun v => ∀ r, EC (Paint.walk u r v) c 1)
    (fun _ _ => EC.arg) (fun b v go r => ?_) v r
  rcases b with ⟨x,j⟩
  rw [Paint.walk]
  exact EC.visit (turn (c:=c-(fee I+fee E+9)) e r j x (by omega))
    (fun _ => go () (r+1)) (turn_paid _ _ _ _) (by omega)

abbrev State (n : ℕ) (I E : Type) [Fintype I] := Finset E × OwnerMap n I E × ℕ

def readState (x : State n I E) : Paint.State n I E := (x.1,x.2.1.view,x.2.2)

@[macro_inline] def finishWalk (e : EC u k 0) (D : Finset E) (o : OwnerMap n I E)
    (r : ℕ) (v : Route n I E) (hc : k+3*fee I+2*fee E+78 ≤ c := by decide) :
    EF' (Flow.exec (Paint.walk u r v) (D,o.view,r+v.length)) readState c 4 := by
  have h : (lengthRun v).work ≤ listCost 1 v.length := by
    have hh := Nat.mul_le_mul_right (v.length+1) (show 2 ≤ limit v.length by unfold limit;omega)
    simp only [lengthRun_eq,Run.step,listCost,Nat.mul_assoc 512]
    omega
  refine EF'.mono (c:=c-1+1) ?_ (by omega) le_rfl
  refine EF'.preparePaid (c:=c-1) (a:=2) (i:=v.length) (fun _ => lengthRun v)
    (by rw [lengthRun_eq];rfl) h (by rw [lengthRun_eq];rfl) ?_
    (Toll.finish (Toll.exec _ (walk_paid _ _ _)))
  intro z hz
  rw [← hz]
  exact EF'.exec (view:=readState) (walk e r v (by omega)) (D,o,r+z)

end Rank2.Online.Batch.Dye
