import Rank2.Online.Flow
import Rank2.Auto.Rules

/-! The common case when continuation labels already have executable
representations. Only the visited continuation is built. -/
set_option autoImplicit false
namespace Rank2.Online.Auto
open Large
variable {A B C : Wire} {α β : Type} {a b c d : ℕ}
    {p q : Flow A B α}

@[macro_inline] def up (e : EF p c a) (h : a ≤ b) : EF p c b :=
  EF'.mono e le_rfl h

@[macro_inline] def bind {f : α → Flow B C β} (e : EF p c a)
    (k : ∀ i, EF (f i) c b) : EF (p.bind f) c (a+b+1) :=
  EF'.bind (view:=id) (out:=id) e k

@[macro_inline] def keep (e : EF p c a) : EF p.keep c (a+1) :=
  EF'.keep e

@[macro_inline] def test {r : Code A Flag} (e : EC r c a)
    (f : Unit → EF p c b) (g : Unit → EF q c d) (hc : a+max b d+1 ≤ c := by decide) :
    EF (Flow.test r p q) c 0 :=
  EF'.test e f g hc

@[macro_inline] def finish (e : EF p c a) : EC p.finish c (a+1) := EF'.finish e

@[macro_inline] def route {f : α → Code B C} (e : EF p c a)
    (k : ∀ i, EC (f i) c b) : EC (p.route f) c (a+b+1) :=
  EF'.route (view:=id) e k

@[macro_inline] def map {f : α → β} (e : EF p c a) :
    EF (p.map f) c (a+1) :=
  EF'.map (out:=id) e f (fun _ => rfl)

@[macro_inline] def ignoreOutput (e : EF p c a) :
    EF p.ignoreOutput c (a+1+2+1) := EF'.ignoreOutput e

end Rank2.Online.Auto

