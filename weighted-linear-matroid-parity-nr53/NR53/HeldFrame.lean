import NR53.HeldStop

/-! A change on one side is sound even in the presence of arbitrary held directions on the other. Prove that first against a single opposite axis and then against both terms of a direction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c : ℕ} {B A : Grid F}
variable {z : Frame F} {x : Stop F}
variable {b o : Bool} {D : Board F} {a d : Ray F} {L R : Basis F}

def side (z : Frame F) (b : Bool) := if b then z.2.2.1 else z.2.2.2
def width (z : Frame F) (b : Bool) := span z.1.1 z.1.2 b
def other (z : Frame F) (b : Bool) := span z.1.2 z.1.1 b
def view (z : Frame F) : Grid F := express (read z.2.1) z.2.2.1 z.2.2.2

def setSide (z : Frame F) (b : Bool) (D : Board F) (L : Basis F) : Frame F :=
  (z.1,D,if b then (L,z.2.2.2) else (z.2.2.1,L))

theorem Stored.fit (v : Stored z w) (b : Bool) : Fits (width z b) (side z b) := by
  cases b
  · exact v.right
  · exact v.left

theorem Stored.change (v : Stored z w) (u : Valid z.1.1 z.1.2 D)
    (l : Short z.1.1 z.1.2 c D) (e : Fits (width z b) L) : Stored (setSide z b D L) c := by
  cases b
  · exact ⟨u,l,v.left,e⟩
  · exact ⟨u,l,e,v.right⟩

def Matches (z : Frame F) (b : Bool) (D : Board F) (L : Basis F) :=
  ∀ i < width z b, ∀ j < other z b, probe (line D b) (L i) (site j) =
    probe (line z.2.1 b) (side z b i) (site j)

theorem probe_split :
    probe B a d = mix d (probe B a (site d.1.1)) (probe B a (site d.1.2)) := by
  dsimp [probe,site,apply4,mix]
  ring

theorem Matches.at_ray (u : Matches z b D L) (l : i < width z b) (e : In (other z b) a) :
    probe (line D b) (L i) a = probe (line z.2.1 b) (side z b i) a := by
  rw [probe_split,u _ l _ e.1,u _ l _ e.2,← probe_split]

theorem Matches.view_eq (u : Matches z b D L) (v : Stored z w)
    (l : i < z.1.1) (e : j < z.1.2) :
    view (setSide z b D L) i j = view z i j := by
  cases b
  · have a := u.at_ray (i:=j) e (a:=z.2.2.1 i) (v.left _ l)
    change probe (fun i j => read D j i) (L j) (z.2.2.1 i) =
      probe (fun i j => read z.2.1 j i) (z.2.2.2 j) (z.2.2.1 i) at a
    rw [probe_transpose (B:=read D),probe_transpose (B:=read z.2.1)] at a
    exact a
  · exact u.at_ray (i:=i) l (a:=z.2.2.2 j) (v.right _ e)

end NR53.Held
