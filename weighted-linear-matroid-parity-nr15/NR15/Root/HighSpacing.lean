import NR15.Root.HighPulse
import NR15.Root.HighDrift
import NR53.MetricMove

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glow
open NR53.Phys NR53.Skew NR53.Front NR53.Wedge
variable {F U H : Type} [Field F] [DecidableEq F] {n p r e v : ℕ} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {d : Gap (Fin n)}
  {z : Depot F} {s : Search.Labels} {a : Mem ℕ}
  {L : Prices r e} {A : Mat F r p} {w : Fin p → ℤ} {B : Selection p} {S : Selection r}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {G : Locations r e v} {u : Fin v → ℕ}
  {live : Mem Bool} {strength names : Mem ℕ}


def target (L : Prices r e) (S : Selection r) : Gap (↥S) where
  val i j := 2 * L.dist i.val j.val
  nn i j := by
    have h := L.dist_triangle i.val j.val i.val
    rw [L.dist_self,L.dist_comm j.val] at h;omega
  self i := by simp
  symm i j := congrArg _ (L.dist_comm _ _)
  tri i j k := by have := L.dist_triangle i.val j.val k.val;omega

theorem spaced (c : Chart A w B S L z R P f m g)
    (loc : Covers d L S z.1.2) (fit : G.Fits L) (ok : G.Legal L u) :
    Spacing d (tip m g) (site G S) (grant u) (target (G.move L u) S) := by
  constructor
  · intro i j e
    change 2*(G.move L u).dist i.val j.val = _
    rw [fit.kept _ e,mul_zero]
  intro i j e
  have h := fit.cross (x:=i.val) (y:=j.val) e ok
  have k := loc _ i.property _ j.property _ _ (c.pins.slot i) (c.pins.slot j)
  change 2*(G.move L u).dist i.val j.val + ((2*u (G.site i.val):ℕ):ℤ) +
    ((2*u (G.site j.val):ℕ):ℤ) ≤ d.val (m (g i)) (m (g j))
  omega

def filter (u : Fin v → ℕ) (keep : Fin v → Prop) (k : Fin v) :=
  if keep k then u k else 0

theorem partial_legal (ok : G.Legal L u) (keep : Fin v → Prop) :
    G.Legal L (filter u keep) := by
  intro i
  apply le_trans _ (ok i)
  unfold Locations.drop
  refine sum_le_sum fun k _ => ?_
  unfold Locations.toll filter
  split_ifs <;> omega

theorem partial_grant (u : Fin v → ℕ) (keep : Fin v → Prop) :
    grant (filter u keep) = cap id keep (grant u) := by
  funext i;simp only [grant,filter,cap,id]
  split <;> simp

theorem passed [Nonempty (↥S)] (c : Chart A w B S L z R P f m g)
    (q : Spacing d (tip m g) (site G S) (grant u) (target (G.move L u) S)) :
    Covers (Spacing.body d (tip m g) (site G S) (grant u) (target (G.move L u) S))
      (G.move L u) S z.1.2 := by
  intro i hi j hj x y hx hy
  let a : ↥S := ⟨i,hi⟩
  let b : ↥S := ⟨j,hj⟩
  have e : x = tip m g a := Fin.ext (hx.symm.trans (c.pins.slot a))
  have f : y = tip m g b := Fin.ext (hy.symm.trans (c.pins.slot b))
  rw [e,f,q.arrival];exact le_rfl

end Glow
end NR15.Root.High
