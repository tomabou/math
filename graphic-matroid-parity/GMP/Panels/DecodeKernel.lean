import GMP.Panels.DecodeBalance

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

open Harmonic Matrix

variable {b₀ c₀ : Bit}


theorem interior_charge (run : Change.Lineage G.matrix s t h.code) (i : ℕ) (Q : UMP.Selection m)
    (mx : x ∈ h.zone i Q) :
    face t (h.weight i Q - h.extendMajor run (h.weight i Q)) x = (h.K0 *ᵥ h.beta i Q) x := by
  have null : face t (h.weight i Q) x = 0 := h.null x mx
  have line (E C : SignalSpace n m) : face t (E-C) x = face t E x - face t C x := by
    simp only [face,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [line,null,h.extend_reply,show ∀ a : Bit,0-a=a by decide]
  rfl

theorem decode_exists (run : Change.Lineage G.matrix s t h.code)
    (hi : h.family.keep k i) (Q : UMP.Selection m) :
    ∃ a : Bit, h.Decoded i Q (h.beta i Q) a := by
  let E := h.weight i Q - h.extendMajor run (h.weight i Q)
  have tips : h.TipSignal E := h.tips_diff run (h.carrier_weight _ _) (h.kill_weight hi _)
  have quiet (e : Node n m × Node n m) (me : e ∈ t.dummy) (m : e.2 ∈ h.members i) :
      face t E e.2 = 0 := by
    rw [show face t E e.2 = _ from h.interior_charge run i Q
      ((h.zone_dummy ⟨_,me,.inr rfl⟩).mpr m),Matrix.mulVec,dotProduct]
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_left (h.K0_minor (h.major_dummy ⟨_,me,.inr rfl⟩) _) _
  have dip := h.trim_dipole hi tips quiet
  refine ⟨face t (h.trim i E) (h.bud i),h.beta_within hi Q,h.beta_edge run hi Q,?_⟩
  intro x m
  obtain ⟨mx,major⟩ := h.cluster_mem hi m
  have fee := h.dipole_read run hi (mem_inter.mp mx).1 major dip
  rw [h.trim_unchanged hi (mem_inter.mp mx).1 (fun y _ => tips y),
    h.interior_charge run i Q mx] at fee
  exact fee

end GMP.Panels.FrozenChart
