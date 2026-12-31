import Rank2.OnlineExposure.Search
import Rank2.OnlineExposure.Signals

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Audit Expose.Play OnlineInner
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


namespace Search

noncomputable def pairF (o : Fin m) (s : PairAt m → Bool) : Code A (Grow.Pair m) :=
  Frag.seek (fun i => .flag (s i)) (fun i => .pair (.addr i.1) (.addr i.2))
    (.pair (.addr o) (.addr o))

def pairEC (o : Fin m) (s : PairAt m → Bool) : EC (pairF o s (A:=A)) permit 8 := by
  emit_ec [@EC.scan]

def pick (o : Fin m) (s : PairAt m → Bool) : Select A B (PairAt m) :=
  fun k => Cmd.hand (Reader.pairAt o) (pairEC o s) k

noncomputable def test (x y : MaskBits m) : Code A Flag :=
  Frag.every (fun i => .flag (x i == y i))

def testEC (x y : MaskBits m) : EC (test (A:=A) x y) permit 4 := by
  emit_ec [@EC.allTests]

def equal (x y : MaskBits m) : Select A B Bool :=
  fun k => Cmd.hand Reader.bit (testEC x y) k

variable [Field K] [DecidableEq K] {g : Gauge K} {z : A K}

theorem pick_ok (o : Fin m) (s : PairAt m → Bool) (he : ∃ i, s i = true) :
    Signals g (pick (B:=B) o s) z (fun i => s i = true) (m*m*Dispatch.rate m) 0 := by
  have ha : Yields g (pairF o s) z (fun i => s i = true)
      (Fintype.card (PairAt m)*(1+1)+2) 0 :=
    Yields.seek (T:=fun i => s i = true)
      (fun i => Tests.make (Cost.flag g z (s i)) (by simp))
      (fun i h => ⟨i,(Cost.addr g z i.1).pair (Cost.addr g z i.2),h⟩)
      (fun h => False.elim (h _ he.choose_spec))
  obtain ⟨i,hi,h⟩ := ha
  refine Signals.hand (hc:=by decide) (ha:=by decide) (Reader.pairAt o) (pairEC o s) i hi ?_ ?_
  · exact h
  rw [pair_fee]
  have h₀ : 0 < m := Nat.zero_lt_of_lt o.isLt
  have h₁ : 1 ≤ m*m := Nat.mul_pos h₀ h₀
  have h₂ := Nat.le_mul_of_pos_left (Bridge.frames m) h₁
  simp only [PairAt,Fintype.card_prod,Fintype.card_fin,Dispatch.rate,Dispatch.depth]
  nlinarith

theorem equal_ok (o : Fin m) (x y : MaskBits m) :
    Signals g (equal (B:=B) x y) z (fun u => u = true ↔ carrier x = carrier y)
      (m*Dispatch.rate m) 0 := by
  have he := Tests.every (T:=fun i => i ∈ carrier x ↔ i ∈ carrier y)
    (fun i => Tests.make (Cost.flag g z (x i == y i))
      (by rw [beq_iff_eq];exact Bool.eq_iff_iff))
  obtain ⟨b,hb,h⟩ := he.iff Set.ext_iff.symm
  refine Signals.hand (hc:=by decide) (ha:=by decide) Reader.bit (testEC x y) b hb ?_ ?_
  · exact h
  rw [Fintype.card_fin]
  have : 0 < m := Nat.zero_lt_of_lt o.isLt
  change _ + 1 ≤ _
  unfold Dispatch.rate
  nlinarith

end Search

end Rank2.OnlineExposure
