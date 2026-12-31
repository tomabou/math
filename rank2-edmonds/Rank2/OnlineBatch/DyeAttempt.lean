import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.DyeOwner
import Rank2.OnlineBatch.DyeWalk
import Rank2.Large.Colour

/-! One coloring root and the ordered sweep. On the failing branch only
the exhausted set changes. On success the walk updates both tables. -/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Rank2.Online.Batch.Dye
open Large Paint Listing
variable {I E : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype E] [Address E] [Listing E] [DecidableEq E] [Numbered E]
    {n s c k : ℕ} {W : Wire}

variable {u : Engine n I E s}

@[macro_inline] def attemptRaw (e : EC u k 0) (S : Finset E) (l : Reader E ℕ)
    (d : ℕ) (p : Prices n I) (x : E) (D : Finset E) (o : OwnerMap n I E) (r : ℕ)
    (hc : k+3*charge n I E ≤ c := by decide) :
    EF' (Paint.attempt u S l.view d p.view x D o.view r) readState c (3*fee I+29) := by
  have h := hc
  unfold charge at h
  rw [Paint.attempt]
  refine EF'.mono (a:=0+(1+(3*fee I+21+4+1)+1)+1) ?_ le_rfl (by omega)
  refine EF'.bind (a:=0) (b:=1+(3*fee I+21+4+1)+1)
    (screen S D o x (by omega)) ?_
  rintro (_|_)
  · exact (EF'.ret (view:=readState) (D,o,r)).mono le_rfl (by omega)
  rw [← Numbered.size_card]
  refine EF'.bind (a:=1) (b:=3*fee I+21+4+1)
    (dfs l p o s (Numbered.size E+d+1) x D (by omega)) ?_
  rintro ⟨B,_|v⟩
  · exact (EF'.ret (view:=readState) (B,o,r)).mono le_rfl (by omega)
  refine EF'.bind (a:=3*fee I+21) (b:=4) (exchange (c:=c) o v (by omega)) ?_
  exact fun o' => finishWalk (c:=c) e B o' r v (by omega)

set_option maxHeartbeats 215000 in
@[noinline, nospecialize] def attemptExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Engine n I E s))
    (e : EC guarded.spec k 0) (S : Finset E) (l : Reader E ℕ)
    (d : ℕ) (p : Prices n I) (x : E) (D : Finset E) (o : OwnerMap n I E) (r : ℕ)
    (hc : k+3*charge n I E ≤ c)
    (height : K → ℕ) (data : Storage (Paint.Book n I E s) K) :=
  (attemptRaw e S l d p x D o r hc).run height data

@[noinline, nospecialize] def attemptJob (guarded : Guard (Engine n I E s))
    (e : EC guarded.spec k 0) (S : Finset E) (l : Reader E ℕ)
    (d : ℕ) (p : Prices n I) (x : E) (D : Finset E) (o : OwnerMap n I E) (r : ℕ)
    (hc : k+3*charge n I E ≤ c) :
    EF' (Paint.attempt guarded.spec S l.view d p.view x D o.view r) readState c (3*fee I+29) :=
  { run := fun height data => attemptExec guarded e S l d p x D o r hc height data
    ok := (attemptRaw e S l d p x D o r hc).ok
    same := (attemptRaw e S l d p x D o r hc).same }

@[macro_inline] def attempt (e : EC u k 0) (S : Finset E) (l : Reader E ℕ)
    (d : ℕ) (p : Prices n I) (x : E) (D : Finset E) (o : OwnerMap n I E) (r : ℕ)
    (hc : k+3*charge n I E ≤ c := by decide) :
    EF' (Paint.attempt u S l.view d p.view x D o.view r) readState c (3*fee I+29) :=
  Guard.call (P:=fun g : Engine n I E s =>
      EC g k 0 → EF' (Paint.attempt g S l.view d p.view x D o.view r) readState c (3*fee I+29))
    (fun g e => attemptJob g e S l d p x D o r hc)
    (u) e

omit [Listing I] [Listing E] [DecidableEq I] in
theorem root_paid (S D : Finset E) (o : Owner n I E) (x : E) :
    Toll (Paint.screen (W:=W) S D o x) 1 := by
  rw [Paint.screen]
  refine Toll.test (m:=0) (n:=0) ?_ (Toll.ret _) (AtLeast.none _)
  refine Toll.weaken (Toll.bind (n:=0) (Toll.scanAll _) ?_) (Nat.zero_le _)
  exact fun _ => Toll.note _ (AtLeast.none _)

omit [Listing I] [Listing E] in
theorem attempt_paid (u : Engine n I E s) (S : Finset E) (l : E → ℕ)
    (d : ℕ) (p : Slot n I → ℕ) (x : E) (D : Finset E) (o : Owner n I E) (r : ℕ) :
    AtLeast (Paint.attempt u S l d p x D o r).finish 1 := by
  rw [Paint.attempt]
  exact Toll.prefix (root_paid _ _ _ _)

@[macro_inline] def sweepRaw (e : EC u k 0) (S : Finset E) (l : Reader E ℕ)
    (d : ℕ) (p : Prices n I) (L : List E) (D : Finset E) (o : OwnerMap n I E) (r : ℕ)
    (hc : k+3*charge n I E+3*fee I+30 ≤ c := by decide) :
    EF' (Paint.sweep u S l.view d p.view L D o.view r) readState c 1 := by
  refine descendList (P:=fun L => ∀ D (o : OwnerMap n I E) r,
    EF' (Paint.sweep u S l.view d p.view L D o.view r) readState c 1)
    (fun _ D o r => EF'.ret (view:=readState) (D,o,r))
    (fun x L go D o r => ?_) L D o r
  rw [Paint.sweep]
  exact EF'.visit (attempt (c:=c-(3*fee I+30)) e S l d p x D o r (by omega))
    (fun b => go () b.1 b.2.1 b.2.2) (attempt_paid _ _ _ _ _ _ _ _ _) (by omega)

set_option maxHeartbeats 215000 in
@[noinline, nospecialize] def sweepExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Engine n I E s))
    (e : EC guarded.spec k 0) (S : Finset E) (l : Reader E ℕ)
    (d : ℕ) (p : Prices n I) (L : List E) (D : Finset E) (o : OwnerMap n I E) (r : ℕ)
    (hc : k+3*charge n I E+3*fee I+30 ≤ c)
    (height : K → ℕ) (data : Storage (Paint.Book n I E s) K) :=
  (sweepRaw e S l d p L D o r hc).run height data

@[noinline, nospecialize] def sweepJob (guarded : Guard (Engine n I E s))
    (e : EC guarded.spec k 0) (S : Finset E) (l : Reader E ℕ)
    (d : ℕ) (p : Prices n I) (L : List E) (D : Finset E) (o : OwnerMap n I E) (r : ℕ)
    (hc : k+3*charge n I E+3*fee I+30 ≤ c) :
    EF' (Paint.sweep guarded.spec S l.view d p.view L D o.view r) readState c 1 :=
  { run := fun height data => sweepExec guarded e S l d p L D o r hc height data
    ok := (sweepRaw e S l d p L D o r hc).ok
    same := (sweepRaw e S l d p L D o r hc).same }

@[macro_inline] def sweep (e : EC u k 0) (S : Finset E) (l : Reader E ℕ)
    (d : ℕ) (p : Prices n I) (L : List E) (D : Finset E) (o : OwnerMap n I E) (r : ℕ)
    (hc : k+3*charge n I E+3*fee I+30 ≤ c := by decide) :
    EF' (Paint.sweep u S l.view d p.view L D o.view r) readState c 1 :=
  Guard.call (P:=fun g : Engine n I E s =>
      EC g k 0 → EF' (Paint.sweep g S l.view d p.view L D o.view r) readState c 1)
    (fun g e => sweepJob g e S l d p L D o r hc)
    (u) e

end Rank2.Online.Batch.Dye
