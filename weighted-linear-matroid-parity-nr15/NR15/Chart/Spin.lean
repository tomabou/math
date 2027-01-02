import NR15.Chart.Correction

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chart
open NR53 Matrix Finset Skew NR53.Branched
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p h n m : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {B C : Matrix (Fin n) (Fin n) F} {D : Matrix (Fin m) (Fin m) F}

open NR53.Wedge NR53.Wedge.Spin.Fold NR53.Phys
variable {q : Fin n → F × F} {xs : List (Slip F (Fin n))}
    {μ : Fin n → Fin n} {i : Fin n} {f : Fin n → F}

open NR53.Front NR53.Branched.Reduce NR53.Branched.Reduce.Peel
variable [DecidableEq F] {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {w : Fin p → ℤ} {L : Prices r h}
  {α : Spin.Structure (Fin n)} {m₀ : Bool} {t : Replace.Packet F}
  {D₀ : Marks F} {q₀ : Fin n → ℤ} {E : Change F p}
  {t₀ : Reduce.Peel.State F}


abbrev MixTable (F : Type) := Mem (ℕ × F × F)

def adjustCell (v : Addr) (l : Mem Bool) (y : MixTable F) (D : Marks F) (i : ℕ) :=
  let x := (y (v.1 i)).2
  let b := (y (v.2.1 (v.1 i))).2
  let c := (x.1,x.2,b.2,b.1)
  compose (if l i then c else inverse (transpose c)) (D i)

def adjusted (p : ℕ) (v : Addr) (l : Mem Bool) (y : MixTable F) (D : Marks F) : Marks F :=
  tab (0,0,0,0) p (adjustCell v l y D)

def collect (n : ℕ) (t : Replace.Packet F) (π : Mem ℤ) : MixTable F :=
  (Reduce.Peel.finish n (Reduce.pack n t) π).2.1

def update (p n : ℕ) (v : Addr) (l : Mem Bool) (t : Replace.Packet F)
    (π : Mem ℤ) (D : Marks F) :=
  adjusted p v l (collect n t π) D

/-- Provenance relative to the precise old labels, with no stored proof data. -/
def Recorded (A : Mat F r p) (J : Selection p) (a : Layout p S n)
    (x : Tableau F) (d : Marks F) :=
  ∃ U : Change F p, Shows d U ∧ Balance (rewriteMat A U) J a (readable n x)

theorem Tracks.recorded (h : Tracks A J S (z,x,v) D₀) (nn : n = z.1.1.1.1.1)
    (u : Branched.Names a v) : Recorded A J a x D₀ := by
  obtain ⟨U,l,m⟩ := h
  exact ⟨U,l,m n nn _ u⟩

theorem Recorded.tracks (h : Recorded A J a x D₀) (nn : n = z.1.1.1.1.1)
    (u : Branched.Names a v) : Tracks A J S (z,x,v) D₀ := by
  obtain ⟨U,l,m⟩ := h
  exact ⟨U,l,mark nn u m⟩

theorem Recorded.change (h : Recorded A J a x D₀)
    (p₁ : Branched.Names a v) (p₂ : Masks l J S)
    (good : Gathers a.peer xs (fun i => x.2 i.val) t₀)
    (e : Partners a.peer (twos xs))
    (eq : pairsAt a.peer (readable n x) (totalMix a.peer (twos xs)) =
      readable n (Reduce.Peel.send x.1 t₀).1) :
    Recorded A J a (Reduce.Peel.send x.1 t₀).1
      (adjusted p v l.1 t₀.2.1 D₀) := by
  obtain ⟨U,k,m⟩ := h
  let M := coordinates a (totalMix a.peer (twos xs))
  have u := correction_valid J (W:=M) fun i => (det_coord e i).trans_ne one_ne_zero
  refine ⟨U.thenUse (axes u),k.thenUse u ?_,?_⟩
  · intro i
    have o := p₁.other i
    rw [p₁.tip] at o
    simp only [adjusted,tab_in _ _ i.isLt,adjustCell,o,p₁.tip,
      (good.2.1 _).1,M,coordinates,correction,p₂.pair]
  rw [← eq]
  exact m.mix e

theorem Recorded.peeled (h : Recorded A J a x D₀)
    (m : Archived a α q₀ x m₀ t) (b : Holds A w L J S a d v l x)
    (tw : Twin a (shades n x)) :
    Recorded A J a (Reduce.Peel.clean n x t).1 (update p n v l.1 t x.2 D₀) := by
  obtain ⟨P₀,A₀,H₀,c,_,_,r⟩ := m.stored
  obtain ⟨xs,q,_,u,β,Q₀,k,z,_⟩ := Spin.Fold.forest c (sign_odd _)
  obtain ⟨γ,B,W,e,y,p₀,r₀⟩ := k.strip (sign_odd _)
  have u₀ : Aligned a β := ⟨z.zone.trans m.sites.zone,fun V => z.edge (m.sites.closed V)⟩
  have j := Reduce.stack u (m.length.trans q.symm)
  have w₀ := Layout.peers k u₀
  have v₀ := Reduce.Peel.gather (π:=fun i => x.2 i.val) j w₀ (p₀:=x.2) (fun _ => rfl)
  obtain ⟨_,b₀⟩ := b.peeled tw u₀ k y p₀ r₀ r v₀
  apply h.change b.names b.mask v₀ w₀
  obtain ⟨C,side,_,f,_⟩ := b.form
  have t₁ : Twin a (signs side) := by
    rw [← show (fun i : Fin n => x.1.2.1 i.val) = side from funext f.color]
    exact tw
  rw [← b₀]
  have z₀ := p₀.expansion w₀ f.graded (Layout.same_side t₁)
  rw [← same_board f] at z₀
  rw [z₀,← r,r₀]
  exact p₀.cuts (B.trans (Spin.pairing H₀))

end NR15.Chart
