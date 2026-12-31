import Rank2.OnlineInner.Blocks
import Rank2.Internal.Alarm

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star Internal.Star.Board Internal.Star.Stride
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Names

@[macro_inline] def endEC {r : SiteAddr A m} {F : Code A (Cut.Track m)}
    (e : EC r permit a) (f : EC F permit b) (hn : k ≤ m)
    (i : Arc k) (hb : b+1 ≤ permit) : EC (endAt r F hn i) permit a := by
  cases i with
  | none => exact e
  | some j => exact (f.read (EC.addr (j.castLE hn) (by decide))
      (by omega)).up (Nat.zero_le _)

abbrev KeyAddr (d m L : ℕ) := SiteAddr (Buffer d m L) m

@[macro_inline] def rawCheck (t : Reads.Kind)
    (i j k l : Guard (KeyAddr d m L))
    (e : EC i.spec permit 32) (f : EC j.spec permit 32)
    (g : EC k.spec permit 32) (h : EC l.spec permit 32) :
    EC (Reads.check (reader .arg) t i.spec j.spec k.spec l.spec) permit 160 := by
  emit_ec [e,f,g,h,BoxRuns.inspectEC,@Blocks.reader]

@[noinline,nospecialize] def inspectEval (t : Reads.Kind)
    (i j k l : Guard (KeyAddr d m L))
    (e : EC i.spec permit 32) (f : EC j.spec permit 32)
    (g : EC k.spec permit 32) (h : EC l.spec permit 32)
    {K : Type} [Field K] [DecidableEq K] (b : K → ℕ) (x : Online.Storage (Buffer d m L) K) :=
  (rawCheck t i j k l e f g h).run b x

@[noinline,nospecialize] def inspect (t : Reads.Kind)
    (i j k l : Guard (KeyAddr d m L))
    (e : EC i.spec permit 32) (f : EC j.spec permit 32)
    (g : EC k.spec permit 32) (h : EC l.spec permit 32) :
    EC (Reads.check (reader .arg) t i.spec j.spec k.spec l.spec) permit 160 where
  run b x := inspectEval t i j k l e f g h b x
  ok := fun b _ _ hx => (rawCheck t i j k l e f g h).ok b hx
  same := fun b z x => (rawCheck t i j k l e f g h).same b z x

@[macro_inline] def readTest {i j k l : KeyAddr d m L} {u v : ℕ}
    (t : Reads.Kind) (e : EC i permit a) (f : EC j permit b)
    (g : EC k permit u) (h : EC l permit v)
    (ha : a ≤ 32) (hb : b ≤ 32) (hu : u ≤ 32) (hv : v ≤ 32) :
    EC (Reads.check (reader .arg) t i j k l) permit 160 :=
  (inspect t (Guard.wrap i) (Guard.wrap j) (Guard.wrap k) (Guard.wrap l)
    ((e.up ha).adjust (Guard.spec_wrap _).symm)
    ((f.up hb).adjust (Guard.spec_wrap _).symm)
    ((g.up hu).adjust (Guard.spec_wrap _).symm)
    ((h.up hv).adjust (Guard.spec_wrap _).symm)).adjust (by simp only [Guard.spec_wrap])

@[macro_inline] def rawChoose (d L : ℕ) (u : Bool) (l : Fin m) :
    EC (Star.Plan.choose (scheme .arg) (reader .arg) u l :
      Code (Buffer d m L) (Stride.Result m)) permit 16 := by
  emit_ec [@EC.scan,@endEC,@readTest]

@[noinline,nospecialize] def chooseRun (d L : ℕ) (u : Bool) (l : Fin m)
    {K : Type} [Field K] [DecidableEq K] (b : K → ℕ) (x : Online.Storage (Buffer d m L) K) :=
  (rawChoose d L u l).run b x

@[noinline,nospecialize] def chooseEC (d L : ℕ) (u : Bool) (l : Fin m) :
    EC (Star.Plan.choose (scheme .arg) (reader .arg) u l :
      Code (Buffer d m L) (Stride.Result m)) permit 16 where
  run b x := chooseRun d L u l b x
  ok := fun b _ _ hx => (rawChoose d L u l).ok b hx
  same := fun b z x => (rawChoose d L u l).same b z x

end Names

end Rank2.OnlineInner
