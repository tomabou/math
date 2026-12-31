import Rank2.Prime.HalfScan
import Rank2.Prime.PathTree

/-! A silent comparison table supplies all first-variation premises for the final scan. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open Numeric
variable {a b t : K} {u v : Fin m}
variable {p q τ σ : Fin m → Fin m}


structure Picture (W : Cells m K) : Prop where
  standard : Standard W
  prime : Naji.Prime (Edge W)
  active : ¬Balanced W
  kind : Full W ∨ Half W
  shadow : Shadow W

omit [DecidableEq K] in
theorem Picture.first (h : Picture W) : First W := by
  obtain ⟨Z,hz,hs,hm⟩ := h.shadow
  have hr : Pulse.Rigid Z := ⟨hs.silent hz,by rw [←hm.edges];exact h.prime,
    by rw [Balanced,←hm.d];exact h.active⟩
  intro i j k hn
  have hn' : Far Z i j := hm.far ▸ hn
  rw [Prime.first,hm.p,hm.h,hm.right]
  exact hr.first_zero hn'.2 k

omit [DecidableEq K] in
theorem Picture.valid (h : Picture W) (e : Edge W i k) (f : Edge W k j)
    (g : Edge W i j) : Rich W ∧ Spread W := by
  have hf : Full W := h.kind.resolve_right
    (fun hs => g (hs.shared e (h.standard.back f) (h.prime.ne g)).2)
  obtain ⟨Z,hz,hs,hm⟩ := h.shadow
  have hv := hs.silent hz
  have hf' := hm.full hf
  have hp : Naji.Prime (Edge Z) := by rw [←hm.edges];exact h.prime
  refine ⟨⟨h.standard,hf,h.prime,?_,?_⟩,?_⟩
  · have ht := hv.straight hf'
    constructor
    · rw [hm.far,hm.d,hm.edges]; exact ht.ext
    rw [hm.far,hm.p,hm.edges]; exact ht.col
  · rw [Angles,hm.far,hm.edges]
    intro i j k hn he hg
    rw [angle,hm.d,hm.h]
    exact hv.angles hn he hg
  rw [Spread,hm.far,hm.p,hm.right]
  exact hv.spread hf' hp

variable {r : Fin m}

def error (W : Cells m K) (p : Fin m → Fin m) (i j k r : Fin m) :=
  Edge W i k ∧
    ((Edge W k j ∧ ((Edge W i j ∧ ¬Pulse.Id W i j k (p k)) ∨
      (Far W i j ∧ third W i j k ≠ 0))) ∨
    (H W k j = 0 ∧ H W i r = 0 ∧ Edge W r j ∧ Locked W i j ∧ fourth W i j k r ≠ 0))

omit [DecidableEq K] in
theorem failed (h : Picture W) (hp : Anchors W p q)
    (he : error W p i j k r) : ¬Mute W (Support.all m) := by
  intro hm
  have hr : Pulse.Rigid W := ⟨hm.silent h.standard,h.prime,h.active⟩
  have hf := face (A := Set.univ) hr hp.off
  rcases he with ⟨e,⟨f,⟨a,b⟩|⟨a,b⟩⟩|⟨u,v,g,hd,hh⟩⟩
  · exact b (hf.pulse trivial trivial trivial e f a)
  · exact b (hf.third trivial trivial trivial e f a)
  exact hh (hf.fourth trivial trivial trivial trivial e g hd v u)

omit [DecidableEq K] in
theorem fourth_failure (h : Picture W) (e : Edge W i k)
    (u : H W k j = 0) (v : H W i r = 0) (f : Edge W r j) (a : Locked W i j)
    (hv : fourth W i j k r ≠ 0) (hm : Mute W s)
    (hi : s i = true) (hj : s j = true) (hk : s k = true) (hr : s r = true) : False := by
  have hd := h.standard.absent a
  have h₁ : Far W i r := ⟨fun he => f (he ▸ hd),v⟩
  have h₂ : Far W k j := ⟨fun he => e (he ▸ hd),u⟩
  exact hv ((hm.silent h.standard).fourth_zero hi hj hk hr a e f v u
    (h.first h₁) (h.first h₂) (h.first (h.standard.sym h₁)) (h.first (h.standard.sym h₂)))

end Scan

end Rank2.Prime
