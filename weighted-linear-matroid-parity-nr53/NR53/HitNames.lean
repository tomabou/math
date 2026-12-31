import NR53.StrandCost
import NR53.HINames
import NR53.TapeCost
import UMP.HIHint

/-! Decoding a projected real path needs only a scan of the retained
endpoints. Each encountered pair writes one bit even if both endpoints
occur. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open Finset UMP.Dictionary UMP.HI.Reverse
variable {r p N j k : ℕ} {J : Selection p} {S : Selection r}

def stored (J : Selection p) (S : Selection r) (w : List (Vertex p r (N+1))) :=
  strand ident (UMP.HI.Reverse.setup J S N) w

def flags (b : Strand) : Mem Bool := Tape.mark (fun j => j/2) b.2

theorem flagged (w : List (Vertex p r (N+1))) (i : Fin p) :
    flags (stored J S w) i.val = true ↔ i ∈ UMP.Reserve.names w := by
  unfold flags stored strand UMP.Reserve.names
  dsimp only
  rw [Tape.mark_raw,List.mem_toFinset,List.mem_filterMap]
  constructor
  · rintro ⟨v,m,h⟩
    obtain ⟨mem,t⟩ := List.mem_filter.mp m
    refine ⟨v,mem,?_⟩
    rcases v with ⟨l,b⟩|z|z
    · have he : l.val = i.val := by cases b <;> simp [ident,leg] at h <;> omega
      rw [Fin.ext he]
    · contradiction
    · contradiction
  · rintro ⟨v,m,h⟩
    refine ⟨v,List.mem_filter.mpr ⟨m,?_⟩,?_⟩
    · rcases v with a|a|a <;> first | rfl | contradiction
    rcases v with ⟨l,b⟩|a|a
    · change some l = some i at h
      rw [Option.some.inj h]
      cases b <;> simp [ident,leg]; omega
    · contradiction
    · contradiction

def Roots (w : List (Vertex p r (N+1))) :=
  ∃ i : Fin r, w.head? = some (.inr (.inl i)) ∧ ∀ l, .inr (.inl l) ∈ w ↔ l = i

theorem at_root (w : List (Vertex p r (N+1))) (i : Fin r) (h : Roots w) :
    (stored J S w).1 = 2*p+i.val ↔ Sum.inr (Sum.inl i) ∈ w := by
  obtain ⟨l,e,m⟩ := h
  simp [stored,strand,e,ident,m,Fin.ext_iff,eq_comm]

theorem paid_flags {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    (m : I → Strand) (h : Budget T) (le : ∀ i, ((m i).2.1:ℝ) ≤ T i) :
    Paid F m (fun i => flags (m i)) T :=
  Paid.input.snd.seq (Tape.paid_mark _ (Fixed.var.quot (.num 2)) _ h le)

end NR53.Ordinary.HI
