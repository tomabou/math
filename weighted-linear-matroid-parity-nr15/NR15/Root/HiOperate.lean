import NR15.Root.HiInstance

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {H : Kit F}
    {v w : Body F} {t : Stage F} {I X D Y : Type} {δ : ℝ} {b c k l : ℕ}

namespace Cell
variable (v₀ : X → Body F) (input : X → D) (f : X → ℕ)
    (m : ∀ x, Move (v₀ x) Y)
    (y : Performs v₀ input m δ k l H.k f) (d : Program H δ c)
    (V : I → X) (S : I → H.X)
    (p : ∀ i, (Cell.mk (H:=H) (v₀ (V i)) (S i)).Stable c)
    (q : ∀ i, (m (V i)).Valid c)
local notation "U" => (fun i => Cell.mk (H:=H) (v₀ (V i)) (S i))
local notation "M" => (fun i => m (V i))
local notation "A" => (fun i => Move.a (M i))
local notation "P" => (fun i => size (Body.t (v₀ (V i))))
local notation "K" => (fun i => Body.K (v₀ (V i)))
local notation "W" => (fun i => Body.K (Move.w (M i)))

include y d p q

set_option maxHeartbeats 680000 in
theorem operate :
    Paced F (fun i => ((U i).code,input (V i))) (fun i => ((U i).next (M i)).code)
      (fun i => (U i).fee (M i)) (fun i => Epoch.factor l (total (P i))) := by
  let T := fun i => (U i).fee (M i)
  let R := fun i => Epoch.factor l (total (P i))
  have ok := fun i => (U i).good (M i) (p i) (q i)
  have st := fun i => (U i).maintenance (M i) d (p i) (q i) (y.bill _)
  have c₀ (i) : (M i).before ≤ T i ∧ (U i).spent (M i) ≤ T i ∧
      (M i).after ((U i).remove (M i)) ≤ T i ∧ (U i).work (M i) ≤ T i := by
    obtain ⟨a,b,e,r⟩ := (st i).2.1
    unfold T fee
    exact ⟨by linarith only [a,b,e,r],by linarith only [a,b,e,r],
      by linarith only [a,b,e,r],by linarith only [a,b,e,r]⟩
  have g := Paced.input (F:=F) (a:=fun i => ((U i).code,input (V i))) (T:=T) (Q:=R)
  have j := g.snd.seq ((y.start.pull V).mono (fun i => (c₀ i).1))
  have l₀ : Paced F (fun i => ((U i).code,input (V i)))
      (fun i => request H (P i) (A i) (K i) (W i) (S i)) T R := by
    refine (g.fst.fst.snd.fst.pair
      (j.fst.snd.fst.pair (j.snd.fst.pair g.fst.snd))).congr ?_
    intro i
    change ((v₀ (V i)).code.2.1,(M i).w.code.2.1,(A i).log,S i) = _
    rw [Body.code_eq,Body.code_eq,(q i).stage]
    rfl
  have h := l₀.thenPaid ((d.pay_drop P A K W S ok).mono (fun i => (c₀ i).2.1))
  have z := y.finish V (fun i => H.probes (P i) (A i) (K i) (W i) (S i))
    (fun i => (U i).remove (M i)) (fun i => (d.remove _ _ _ _ _ (ok i)).2)
  have u := (g.snd.pair (j.pair h)).thenPaid (z.mono (fun i => (c₀ i).2.2.1))
  have e := d.pay_grow P A K W S (fun i => (U i).send (M i)) ok
    (fun i => (U i).service (M i) d (p i) (q i) (y.bill _))
  exact j.fst.pair ((l₀.pair u).thenPaid (e.mono (fun i => (c₀ i).2.2.2)))

end Cell
end NR15.Root.High
