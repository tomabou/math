import Rank2.OnlineLocal.Must
import Rank2.Large.Side

/-! Composition under a representation of a control label. -/
set_option autoImplicit false
namespace Rank2.Online.EF'
open Large
variable {A B C W : Wire} {α β I J : Type} {p : Flow A B α}
  {view : I → α} {out : J → β} {a b c d : ℕ}

@[macro_inline] def beforeBy {f : Code W A} (e : EF' p view c a) (r : EC f c b) :
    EF' (p.pre f) view c (b+1+a+1) :=
  (EF.exec r ()).bind (fun _ => e)

@[macro_inline] def afterBy {f : α → Code B C} (e : EF' p view c a)
    (r : ∀ i, EC (f (view i)) c b) : EF' (p.post f) view c (a+(b+1)+1) :=
  e.bind (fun i => EF'.exec (r i) i)

@[macro_inline] def around {f : Code W A} {g : α → Code (Both W B) C}
    (e : EF' p view c a) (r : EC f c b) (s : ∀ i, EC (g (view i)) c d) :
    EF' (p.withData f g) view c (b+1+a+1+1+(d+1)+1) :=
  (e.beforeBy r).keep.afterBy s

@[macro_inline] def onData {f : Code W A} (e : EF' p view c a) (r : EC f c b) :
    EF' (p.runOn f) view c (b+1+a+1+1+2+1) :=
  (e.beforeBy r).ignoreOutput

@[macro_inline] def leftSide (e : EF' p view c a) (W : Wire) :
    EF' (p.left W) view c (1+1+a+1+1+(5+1)+1) :=
  e.around (g:=fun _ => .pair .snd (.seq .fst .snd)) .fst (fun _ => EC.pair .snd (.seq .fst .snd))

@[macro_inline] def rightSide (e : EF' p view c a) (W : Wire) :
    EF' (p.right W) view c (1+1+a+1+1+(5+1)+1) :=
  e.around (g:=fun _ => .pair (.seq .fst .fst) .snd) .snd (fun _ => EC.pair (.seq .fst .fst) .snd)

end Rank2.Online.EF'
