import NR15.Tier.Unique
import NR15.Recursive.Known

/-! The actual known-basis phase input to the recursive solver. -/
set_option autoImplicit false
namespace NR15.Tier.Builder
open NR53 NR15.Recursive
variable {F : Type} [Field F] {x : Input F}

def known (x : Input F) (h : 0 < black x) : Known F where
  data := even x
  basis := start x
  pos := show 0 < 2 * black x by omega
  complete := ⟨seed_free x,size_seed x⟩

theorem known_unique {W : Type} [Fintype W] [DecidableEq W] {K : Matrix (B x) W F}
    {f : B x ⊕ W → F} {leg : Y x → B x ⊕ W}
    (h : 0 < black x) (p : Represents x K f leg (locY x)) (hn : NoNeutral K leg)
    (T : Selection (known x h).data.pairs) (u : CompletePairs (known x h).data.matrix T) :
    T = (known x h).data.decode (known x h).basis :=
  unique p T hn u.1 u.2

variable [DecidableEq F]

theorem paid_known {I : Type*} {T : I → ℝ} (a : I → Input F)
    (pos : ∀ i, 0 < black (a i)) (h : Budget T)
    (room : ∀ i, ((rows (a i) : ℕ):ℝ) * (2 * (limit (a i) + 1 : ℕ) : ℕ) ≤ T i) :
    Paid F a (fun i => ((known (a i) (pos i)).input,test (a i))) T :=
  let p := paid_even a h room
  (p.fst.pair p.snd.fst).pair p.snd.snd

end NR15.Tier.Builder
