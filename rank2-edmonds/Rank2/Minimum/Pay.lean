import Rank2.Internal.HitOrder

/-! One collision forces a specific request to the history ledger. -/


set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}


theorem Clean.mono (hl : Clean g h B D l) (hh : h ≤ h') : Clean g h' B D l := by
  refine ⟨⟨hl.valid,?_,hl.sound.slots,hl.sound.link,fun i =>
    (hl.sound.low i).trans hh,hl.sound.rep⟩,hl.cited⟩
  intro u hu v hv he
  have hs := hl.sound.width u hu v hv he
  let s := l.flat.toRoute.fiber (l.flat.root u)
  have hp : 0 < s.card := card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  have hd := Nat.mul_le_mul_right (h'-h) hp
  have ha : s.card*(h'+5) = s.card*(h+5)+s.card*(h'-h) := by
    rw [←Nat.mul_add];congr 1;omega
  unfold s at ha hd;omega


namespace Sweep
open Internal Code Large Large.Flow
variable {θ φ : Line m → Bool} {z₁ z₂ : Peak} {c₀ : Peak × Peak}
  {W : Wire} {x₀ : W K} {G : Area m} {L : List (Fin m)}

variable [DecidableEq K] {d₁ d₂ : Choice m}



def collide (u : Cover m) (S U : Area m) (θ φ : T → Bool) (k : ℕ) (i : Fin m) :
    Flow (Board m) (Board m) T :=
  (leastFor S U θ φ k i).bind fun d =>
    detect S U θ φ (stretch k) d.p d.q u d.pos

def collideW (m k : ℕ) := leastForW k + Chase.seekW m (sweepW k+20)
def collideH (m k h : ℕ) := Chase.testH m (sweepH k h)

theorem collide_ok (hl : Clean g h B D l) (ha : Ready g h B x l.flat.wt)
    (hb : Ready g h B y l.flat.wt)
    (hx : Strike B x (l.flat.axis (i,α)) k S i₀)
    (hy : Strike B y (l.flat.axis (j,β)) k U i₀)
    (hS : Pocket l.flat.toRoute i S) (hU : Pocket l.flat.toRoute j U)
    (hi : i₀ ∈ l.flat.toRoute.dead) (hne : i ≠ j) :
    ∃ r o, l.recs r = some o ∧ (Jobs.pair i j o (S ∪ U)).Valid k B D l ∧
      Holds (collide l.page S U (Lens.rule l.flat.toRoute (i,α))
        (Lens.rule l.flat.toRoute (j,β)) k i₀) (height g)
        (board l B x y l.flat.wt) (board l B x y l.flat.wt)
        r (collideW m k) (collideH m k h) := by
  have hf := hS.off_axis hl (nontrivial_axis hx.hit)
  have he := hU.excludes (α:=α) hl.valid hl.split hne.symm hy.inside
  rw [←Lens.rule_eq] at hx hy hf
  obtain ⟨d,⟨hg,hp,hq,hd⟩,hm,hw⟩ := leastFor_ok hl.valid ha hb hx hy hi hf
  obtain ⟨r,o,hr,hb',hw'⟩ := detect_ok hl.sound ha hb hx.inside hy.inside _ _
    hp hq hx.size hy.size (Route.dead_eq.mp hg d.pos.2) hd
  rw [Lens.rule_eq,Lens.rule_eq] at hm hb'
  have hu : (S ∪ U).card ≤ packet k := by
    have := card_union_le S U
    have := hx.short
    have := hy.short
    unfold packet;omega
  refine ⟨r,o,hr,Jobs.pair_ok hl hr hu (hx.inside.mono subset_union_left)
    (hy.inside.mono subset_union_right) he hm hb',?_⟩
  unfold collide
  exact (hw.bind hw').weaken le_rfl
    (by unfold sweepH collideH Chase.testH; unfold sweepH;omega)

end Sweep
end Rank2.Local
