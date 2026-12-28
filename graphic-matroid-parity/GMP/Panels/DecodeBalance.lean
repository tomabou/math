import GMP.Panels.DecodeDual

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


theorem leak (hi : h.family.keep k i) (tips : h.TipSignal C) (out : x ∉ h.members i)
    (nz : face t (h.trim i C) x ≠ 0) : x = h.bud i := by
  obtain ⟨y,_,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp hit
  obtain ⟨e,me,rfl⟩ := h.tips_trim tips i y b
  have m : e.1 ∈ h.members i := by
    by_contra no
    exact b (ite_eq_right no)
  have adj : Adj t.A e.1 x := (Physical.bit_ne.mp a).symm
  have eq := (h.walls.fence _ (h.frame.date.member hi.1) e me m x adj).resolve_left out
  by_cases owner : e = (h.tip i,h.bud i)
  · exact eq.trans (congrArg Prod.snd owner)
  exact (out (eq.symm ▸ (h.paired hi.1 me owner).mp m)).elim

theorem trim_dipole (hi : h.family.keep k i) (tips : h.TipSignal C)
    (quiet : ∀ e ∈ t.dummy, e.2 ∈ h.members i → face t C e.2 = 0) :
    h.Dipole i (h.trim i C) (face t (h.trim i C) (h.bud i)) := by
  refine ⟨h.tips_trim tips i,?_⟩
  intro e me
  by_cases eq : h.bud i = e.2
  · rw [← eq,atom,ite_eq_left rfl,mul_one]
  rw [atom,ite_eq_right eq,mul_zero]
  by_cases m : e.2 ∈ h.members i
  · rw [h.trim_unchanged hi m (fun y _ => tips y),quiet _ me m]
  exact not_not.mp (mt (h.leak hi tips m) (Ne.symm eq))

end GMP.Panels.FrozenChart

