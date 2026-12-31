import Rank2.OnlineBatch.Layers

/-! Construct the immutable layer stack. The operand and any
dictionary subtrees are shared by all freshly built levels. -/
set_option autoImplicit false
namespace Rank2.Online
open Large Listing
variable {A W Z : Wire} {a b c d : ℕ}

@[macro_inline] def EC.pairVisit {p : Code A W} {q : Code A Z}
    (e : EC p c a) (t : Unit → EC q d b) (hp : AtLeast p 1)
    (hc : c+a+1 ≤ d := by decide) : EC (p.pair q) d b where
  run h x := join (e.run h x) ((t ()).run h x)
  ok := by
    intro K _ _ N h x y hx
    have ht := e.ok h hx
    have hu := (t ()).ok h hx
    have hs := Sim.join (ht.mono (by omega : c ≤ d) le_rfl) hu
    refine ⟨hs.rep,hs.peak,?_⟩
    simp only [Code.run,Run.bind_work,Run.pure,Nat.add_zero]
    exact ht.paid.visit (hu.paid.extend le_rfl (by omega)) (hp h y) hc
  same := fun h g x => (e.same h g x).join ((t ()).same h g x)

namespace Batch

@[macro_inline] def copies (B T : Type) (m s n : ℕ) (hc : 6 ≤ c := by decide) :
    EC (Layers.copies B T m s n) c 0 :=
  descend (P:=fun k => EC (Layers.copies B T m s k) c 0)
    (fun _ => by rw [Layers.copies];exact EC.addr () (by omega))
    (fun _ ih => by
      rw [Layers.copies]
      exact EC.pairVisit (c:=1) (EC.seq (EC.pair EC.arg (EC.addr ())) EC.fst)
        ih (fun _ _ => le_rfl) hc) n

@[macro_inline] def stackStart (B T : Type) [Fintype B] [Fintype T]
    [Address B] [Address T] [Listing B] [Listing T] (m s n : ℕ)
    (hc : fee T+fee B+24 ≤ c := by decide) :
    EC (Layers.prepare B m s n (T:=T)) c (fee B+20) := by
  emit_ec [@bankStart,@copies]

end Batch
end Rank2.Online
