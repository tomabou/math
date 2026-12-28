import GMP.Panels.HarmonicMajor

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


def Carrier (C : SignalSpace n m) := ∀ x, C x ≠ 0 → h.major x ∨ OnDummy t x

def Killed (_h : FrozenChart G s t k a) (C : SignalSpace n m) :=
  ∀ e ∈ t.dummy, Harmonic.face t C e.1 = 0

noncomputable def majorPart (C : SignalSpace n m) (x : Node n m) := if h.major x then C x else 0

theorem major_known (known : t.known x = true) :
    (config G.matrix s).real x = true ↔ h.major x := by
  obtain ⟨_,tr⟩ := h.ok.1.2.2.2
  have data := (setup_bank (Nat.le_add_right _ _)).census tr
  exact ⟨h.primary _,fun m => (data.2 _ known).resolve_right (fun d => h.major_dummy d m)⟩

theorem coordinates {f : Node n m × Node n m → Node n m}
    (ch : Charted (config G.matrix s) t h.code f)
    (live : h.major x ∨ OnDummy t x) (v : Node n m) :
    glyph (h.code x) v = (if h.major x then atom x v else 0) +
      ∑ e ∈ t.dummy, Pf.contact t e.1 x * atom (f e) v := by
  cases known : t.known x with
  | true =>
    rw [ch.coordinates _ (.inl known)]
    exact congrArg (· + ∑ e ∈ t.dummy, Physical.bit t.A e.1 x * atom (f e) v)
      (if_congr (h.major_known known) rfl rfl)
  | false =>
    have no (e : Node n m × Node n m) (me : e ∈ t.dummy) :
        Pf.contact t e.1 x = 0 :=
      Physical.zero (fun hit => Bool.noConfusion (known.symm.trans (h.tip_neighbor me hit)))
    have mx := live.resolve_right (fun d => Bool.noConfusion (known.symm.trans (h.dummy_known d)))
    rw [h.physical.unknown x known,glyph_unit,ite_eq_left mx,
      sum_eq_zero (fun e me => by rw [no _ me,zero_mul]),add_zero]

end GMP.Panels.FrozenChart
