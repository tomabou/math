import FastLDMI.Window.Patch.Leaves
import FastLDMI.Window.Cache.Interval

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Motion Conform Canopy
noncomputable section
namespace Patch
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D : Decision V K} {order : List V} {b₀ : Bed V K}

/-- A branch installed at a new merger stores only the contacts
owned by its new region. -/
def piece (x : Store V K) (D : Decision V K) (h : V) :=
  Foil.inside (family D.group h) x.B

def cell (x : Store V K) (D : Decision V K) (h : V) : Bed V K :=
  ⟨x.m,x.q,piece x D h⟩

def node (mate : V → V) (x : Store V K) (D : Decision V K) (u : ℤ) (i : V) : Twig V K := by
  classical
  exact match D.mode i with
  | .off => x.nodes i
  | .pin => shorter u (x.nodes i)
  | .full => if Many x D i then .fork u D.row (cell x D i) x.nodes
      else prolong mate x D u (x.nodes i)

def compose (mate : V → V) (x : Store V K) (D : Decision V K) (u : ℤ) : Store V K :=
  ⟨(stage mate x D u).toBed,node mate x D u⟩

def move (mate : V → V) (x : Store V K) (D : Decision V K) (u : ℤ) :=
  release (compose mate x D u)

variable (z₀ : Tier.Move P Y x L D u θ)
include z₀

theorem idle_row (p : D.mode h ≠ .full) :
    node P.mate x D u h = Arbor.replace P.mate x D u h := by
  cases t : D.mode h with
  | full => exact (p t).elim
  | off | pin => simp [node,Arbor.replace,t]

theorem copy (p : rename x D h = h) :
    Copy (fun i => rename x D i = h)
      (Arbor.replace P.mate x D u h) (node P.mate x D u h) := by
  classical
  by_cases w : D.mode h = .full
  · simp only [node,Arbor.replace,w]
    by_cases s : Many x D h
    · simp only [if_pos s]
      rw [(z₀.root_region p w).2]
      refine .fork (fun _ _ => rfl) (fun i j v r => Foil.inside_get ?_ ?_ _)
      · exact family_mem.mpr v
      · exact family_mem.mpr r
    rw [if_neg s,if_neg s]
    obtain ⟨m,t⟩ := z₀.old_region p (.inl s)
    rw [← t]; exact prolong_copy z₀.old m D u
  rw [idle_row z₀ w]
  exact .same _

theorem packet_eq (i : V) :
    below (compose P.mate x D u) i = below (stage P.mate x D u) i := by
  let h := rename x D i
  have p : rename x D h = h := z₀.fixed _
  change packet (node _ _ _ _ h) = packet (Arbor.replace _ _ _ _ h)
  by_cases w : D.mode h = .full
  · obtain ⟨g,r⟩ := z₀.root_region p w
    have e : packet (Arbor.replace P.mate x D u h) = none := by
      classical
      simp only [Arbor.replace,w]
      split
      · exact (z₀.grow w g (by assumption)).1.no_packet
      obtain ⟨m,b⟩ := z₀.old_region p (.inl (by assumption))
      exact (z₀.lengthen w g m (b.trans r) (by assumption)).1.no_packet
    have c := copy z₀ p
    generalize Arbor.replace P.mate x D u h = t at c e ⊢
    generalize node P.mate x D u h = v at c ⊢
    cases c with
    | same => rfl
    | pair => rfl
    | fork => simp only [packet] at e ⊢; split at e <;> simp_all
  rw [idle_row z₀ w]

end Patch

end
end FastLDMI.Gliding
