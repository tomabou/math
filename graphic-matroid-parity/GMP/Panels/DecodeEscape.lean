import GMP.Panels.DecodeReply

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


theorem exterior_wave_zero (mx : x ∈ h.members i) (pulse : Harmonic.Wave t h.K0 x C) :
    h.majorPart (h.exterior i C) = 0 := by
  funext y
  rw [majorPart]
  split
  · next valid =>
    by_cases inH : y ∈ h.members i
    · exact ite_eq_left inH
    rw [exterior,ite_eq_right inH]
    by_contra nz
    exact h.major_dummy ((pulse.pure _ nz).resolve_left (fun e => inH (e.symm ▸ mx))) valid
  rfl

theorem edge_reply (run : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    (mx : x ∈ h.members i) (major : h.major x) (pulse : Harmonic.Wave t h.K0 x C) :
    C (h.bud i) = h.edgeBit i x := by
  have live := h.wave_live major pulse
  have kill : h.Killed C := fun _ me => h.reply_nil pulse me
  have zero := h.exterior_wave_zero mx pulse
  rw [edgeBit]
  split
  · next walks =>
    apply Pf.nonzero
    intro off
    obtain ⟨v,step,out⟩ := walks
    have eq := h.recover (x := v) run (h.exterior_live i live) (h.exterior_killed hi kill off)
    apply step
    rw [h.mark_wave run major pulse]
    split
    · next vis =>
      have eqv := eq vis
      rw [zero,exterior,ite_eq_right out] at eqv
      simpa only [Pi.zero_apply,zero_mul,sum_const_zero] using eqv
    rfl
  next no =>
    obtain ⟨f,ch⟩ := Charted.trace run
    have eq := h.exterior_coordinates hi live kill zero ch (f (h.tip i,h.bud i))
    rw [atom,ite_eq_left rfl,mul_one] at eq
    rw [← eq]
    apply sum_eq_zero
    intro y _
    by_cases inH : y ∈ h.members i
    · rw [exterior,ite_eq_left inH,zero_mul]
    by_cases vis : glyph (h.code y) = 0
    · simp [vis]
    apply mul_eq_zero_of_left
    rw [exterior,ite_eq_right inH]
    by_contra nz
    exact no ⟨y,by rw [h.mark_wave run major pulse,ite_eq_left vis]; exact nz,inH⟩

end GMP.Panels.FrozenChart
