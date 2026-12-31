import Rank2.Online.Address
import Rank2.Internal.HitFilter

/-! Find the minimum along the explicit list of dead sites. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Sweep
open Matrix Transfer Pencil Reach Run Polynomial Code Finset History Large Large.Flow
open Internal (Cost Mid)
variable {m k h : ℕ} {K : Type} [Field K] [DecidableEq K]
  {x y : Fin m → K} {B : Mid m K} {i : Fin m} {g : Gauge K} {l : Log m K}
  {S U : Area m} {θ φ : Line m → Bool}

def leastFor (S U : Area m) (θ φ : Line m → Bool) (k : ℕ) (i : Fin m) :=
  (see S U θ φ (stretch k) i).bind fun c =>
    (strip (Online.ordered S)).bind fun r => scan S U θ φ (stretch k) r (initial i c)

def leastForW (k : ℕ) := leastW k + 9*k^2

theorem leastFor_ok (hl : l.flat.Valid) (ha : Ready g h B x l.flat.wt)
    (hb : Ready g h B y l.flat.wt)
    (hx : Strike B x (Lens.chooseRow θ l.flat.wt) k S i)
    (hy : Strike B y (Lens.chooseRow φ l.flat.wt) k U i)
    (hi : i ∈ l.flat.toRoute.dead)
    (hf : ∀ j ∈ S, ¬ Hits (Lens.chooseRow θ l.flat.wt) j → j ∈ l.flat.toRoute.dead) :
    ∃ d, d.Valid B x y (Lens.chooseRow θ l.flat.wt) (Lens.chooseRow φ l.flat.wt)
        l.flat.toRoute.dead (stretch k) ∧
      EarlierFree B x y (Lens.chooseRow θ l.flat.wt) (Lens.chooseRow φ l.flat.wt) d.p d.q ∧
      Holds (leastFor S U θ φ k i) (height g) (board l B x y l.flat.wt)
        (board l B x y l.flat.wt) d (leastForW k) (sweepH k h) := by
  obtain ⟨c,hs,hw⟩ := see_ok ha hb hx.inside hy.inside θ φ (stretch k) i hx.size hy.size l
  have ht : ∀ j ∈ silentPart l (Online.ordered S), j ∈ l.flat.toRoute.dead :=
    fun j he => ((silent_mem _ _).mp he).2
  obtain ⟨d,hd,hm,_,he⟩ := scan_ok ha hb hx.inside hy.inside θ φ hx.size hy.size l ht
    (initial_ok hx hy hi hs)
  have hr := strip_ok hl ha.row B x y (Online.ordered S)
  unfold leastFor
  refine ⟨d,hd,?_,(hw.bind (hr.bind he)).weaken ?_ (by unfold sweepH guardH;omega)⟩
  · intro j hj hn p q hp hq hv hu
    have h₁ := hx.inside _ hj
    have hh := hm j ((silent_mem _ _).mpr ⟨Online.mem_ordered.mpr h₁,hf _ h₁ hn⟩)
      _ (hp.trans hd.2.1) _ (hq.trans hd.2.2.1) hv hu
    unfold Choice.key at hh;omega
  have hl' : (silentPart l (Online.ordered S)).length ≤ k^2 := by
    refine le_trans (List.length_filter_le ..) ?_
    simpa only [Online.length_ordered] using (show (Online.ordered S).length ≤ k^2 by simpa using hx.short)
  have hr' := Nat.mul_le_mul_right (sweepW k+8) hl'
  rw [Online.length_ordered]
  have hh := hx.short
  unfold leastForW leastW sweepW at *
  omega

end Rank2.Local.Sweep
