import NR15.Flag.PairGauge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.PairGauge
open NR53 NR53.Branched Matrix Finset Skew
open Repair Repair.Actual Repair.Actual.Forest NR15.Chart Phys Front
open scoped Classical
variable {F : Type} [Field F] {r p n : ℕ} {S : Selection r} {J : Selection p}
  {a : Layout p S n} {G : Matrix (Fin n) (Fin n) F} {A : Mat F r p}
  {v : Addr} {l : Ordinary.Answer} {op : MixTable F}
  {x y : Tableau F} {D₀ : Marks F}

def entry (op : MixTable F) (i k : ℕ) :=
  (if i = k then (op i).2.1 else 0)+(if (op i).1 = k then (op i).2.2 else 0)

def atPair (v : Addr) (op : MixTable F) (j : ℕ) : Cell F :=
  let x := v.1 j
  let y := v.2.1 x
  (entry op x x, entry op x y, entry op y x, entry op y y)

def newCell (v : Addr) (l : Mem Bool) (op : MixTable F) (D : Marks F) (i : ℕ) :=
  let c := atPair v op i
  compose (if l i then c else inverse (Chart.transpose c)) (D i)

def updated (p : ℕ) (v : Addr) (l : Mem Bool) (op : MixTable F) (D : Marks F) : Marks F :=
  tab (0,0,0,0) p (newCell v l op D)

theorem entry_eq {i : Fin n} (h : Line op G i) (k : Fin n) :
    entry op i.val k.val = G i k := by
  obtain ⟨j,a,b⟩ := h
  rw [b]
  simp [entry,a,axis,Pi.single_apply,Fin.val_inj,eq_comm]

theorem marked (h : Recorded A J a x D₀) (names : Branched.Names a v) (b : Masks l J S)
    (g : BasisMove a G) (s : ∀ i, G (a.unit i) = axis F (a.unit i))
    (d : ∀ i, Line op G i) (t : readable n y = Repair.transport G (readable n x)) :
    Recorded A J a y (updated p v l.1 op D₀) := by
  obtain ⟨U,k,m⟩ := h
  have u := correction_valid J (nonsingular g)
  refine ⟨U.thenUse (axes u),k.thenUse u ?_,?_⟩
  · intro i
    have o := names.other i
    rw [names.tip] at o
    simp only [updated,tab_in _ _ i.isLt,newCell,atPair,o,names.tip,
      entry_eq (d _),panel,correction,b.pair]
  rw [t]
  exact adjust g s m

def cellAt (x : Chart.Feed F × ℕ) : Cell F :=
  newCell x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2

variable [DecidableEq F] {ι : Type*} {W : ι → ℝ}
set_option maxHeartbeats 1000000 in
theorem fixed_cellAt : Fixed F (cellAt (F:=F)) := by circuit

theorem paid_updated (a : ι → Chart.Feed F)
    (o : Budget W) (k : ∀ i, ((a i).1:ℝ) ≤ W i) :
    Paid F a (fun i => updated (a i).1 (a i).2.1 (a i).2.2.1
       (a i).2.2.2.1 (a i).2.2.2.2) W := by
  have t : Fixed F (fun _ : Chart.Feed F => ((0,0,0,0) : Cell F)) := by circuit
  exact Fixed.payTab Fixed.var.fst t fixed_cellAt a o k

end NR15.Flag.PairGauge

