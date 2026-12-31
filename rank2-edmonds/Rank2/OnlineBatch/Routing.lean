import Rank2.OnlineBatch.Every
import Rank2.Large.Side

/-! Sequencing with additional state carried through the execution.
The output of the continuation may remain in encoded form. -/
set_option autoImplicit false
namespace Rank2.Online.EF'
open Large
variable {W A B C : Wire} {α I J : Type} {view : J → α}
  {p : Flow A B α} {c a b d : ℕ}

@[macro_inline] def pre {f : Code W A}
    (e : EF' p view c a) (r : EC f c b) :
    EF' (p.pre f) view c (b+1+a+1) :=
  (EF.exec r ()).bind (fun _ => e)

@[macro_inline] def runOn {f : Code W A}
    (e : EF' p view c a) (r : EC f c b) :
    EF' (p.runOn f) view c (b+1+a+1+1+2+1) :=
  (e.pre r).ignoreOutput

@[macro_inline] def after {f : α → Code B C}
    (e : EF' p view c a) (r : ∀ i, EC (f (view i)) c b) :
    EF' (p.post f) view c (a+(b+1)+1) :=
  e.bind (fun i => exec (r i) i)

@[macro_inline] def withData {f : Code W A} {g : α → Code (Both W B) C}
    (e : EF' p view c a) (r : EC f c b) (s : ∀ i, EC (g (view i)) c d) :
    EF' (p.withData f g) view c (b+1+a+1+1+(d+1)+1) :=
  (e.pre r).keep.after (f:=g) s

@[macro_inline] def fixed {f : Code W A} {g : Code (Both W B) C}
    (e : EF' p view c a) (r : EC f c b) (s : EC g c d) :
    EF' (p.withData f (fun _ => g)) view c (b+1+a+1+1+(d+1)+1) :=
  e.withData (g:=fun _ => g) r (fun _ => s)

@[macro_inline] def left (e : EF' p view c a) (C : Wire) :
    EF' (p.left C) view c (1+1+a+1+1+(5+1)+1) :=
  e.fixed EC.fst (EC.pair EC.snd (EC.seq EC.fst EC.snd))

@[macro_inline] def right (e : EF' p view c a) (C : Wire) :
    EF' (p.right C) view c (1+1+a+1+1+(5+1)+1) :=
  e.fixed EC.snd (EC.pair (EC.seq EC.fst EC.fst) EC.snd)

@[macro_inline] def cell [Fintype I] [DecidableEq I] (i : I)
    {q : Flow A A α} (e : EF' q view c a) (hc : 3 ≤ c := by decide) :
    EF' (Flow.cell i q) view c (0+1+a+1+1+(0+1)+1) :=
  e.fixed (EC.atIdx EC.arg i (by omega))
    (EC.write EC.fst (EC.addr i (by omega)) EC.snd hc)

end Rank2.Online.EF'
