import NR15.Tier.RgServe
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Thaw.Fast
open Matrix Finset Module Skew Substitute Substitute.Pool Wedge.Recover
open NR53.Recovery NR53.Branched
open NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Nested
open NR53.Recovery.Mid.Fir
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n k v : ℕ} {δ : ℝ} {J : Type*} {T : J → ℝ}
  {B : Base V n} {D : V → Act F n} {d : Desk F} {u : Supply F}
  {Γ : V → Upper (Fin n)} {O : V → FamilyOut F (Fin n)}
  {U : V → Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {root : Fin n → Fin n} {s : Fin n → Bool}
  {solver : Book.Solver F} {C : ℕ}

open NR53.Recovery.Mid.Fir.Fast NR15.Tier.Track
variable {O₀ : V → FamilyOut F (Fin n)}
  {Q : V → Tagged F (Fin n) (Fin n)} {Δ : Finset (Fin n)}
  {b : Wedge.Ext F (Fin n → F)} {S : Set V}
  {w : V → Fin u.1.2.1} {m t : V → ℕ}

variable {x : NR53.Recovery.Mid.Fir.Fast.Deck F} {h : Kit n u}

open NR53.Phys.Reader.Collect.Balance NR53.Postorder.Split.Pages.Compressed
open NR53.Recovery.Mid.Fir.Fast.Segments
variable {M : Mem (Front.Pile F)} {j : ℕ}


abbrev Loaded (F : Type) := NR53.Recovery.Mid.Fir.Fast.Deck F × Blocks.Task F

def assemble (x : Loaded F) (i : ℕ) : CutInput F :=
  let r := x.2.2.2 i
  (r.1,NR53.Recovery.Mid.Fir.Fast.page x.1 r.1.2)

theorem paid_extractAll (a : J → Query F) (e : 0 < δ)
    (q : ∀ i, Approved δ solver C (a i) (T i)) :
    Paid F a (fun i => extractAll solver (a i)) T := by
  have b : Budget T := fun i => (q i).one
  have p : Paid F a a T := .input
  have frame := p.fst.pair
    (p.snd.seq (Ledger.paid_task _ b (fun i => (q i).screen) (fun i => (q i).grid)))
  have u := Fixed.var (F:=F) (X:=Loaded F)
  have w : Fixed F (fun v : Loaded F × ℕ => assemble v.1 v.2) := by wireStep
  have w₀ : Fixed F (fun v : Loaded F => assemble v 0) := by wireStep
  have h := frame.seq (u.fst.fst.snd.payTab w₀ w _ b (fun i => (q i).size))
  have g : Paid F a (fun i => task (a i).1 (a i).2) T :=
    frame.snd.fst.pair (p.fst.fst.snd.pair h)
  choose m w l using (fun i => (q i).account)
  exact g.seq ((paid_extract e w).mono l)

def expose (solver : Book.Solver F) (a : Opaque F × Desk F) :=
  extractAll solver (deck a.1,a.2)

def time (δ : ℝ) (n slots lit k r v D bands j : ℕ) :=
  max (batchTime n slots lit D) (ledgerTime δ n bands lit k r v j)

structure Licensed (δ : ℝ) (solver : Book.Solver F) (C : ℕ)
    (x : Opaque F × Desk F) (t : ℝ) : Prop where
  pre : ∃ D, Bounded x.1.2 x.1.1.1.1 D ∧
    batchTime x.1.1.1.1 x.1.1.1.2.1 (shade x.1.1.1.1 x.1.1).card D ≤ t
  bands : (ends x.1.1).1 ≤ 4*(shade x.1.1.1.1 x.1.1).card + 2
  app : ∃ b, Approved δ solver C (deck x.1,x.2) b ∧ b ≤ t

theorem paid_expose (a : J → Opaque F × Desk F) (e : 0 < δ)
    (w : ∀ i, Licensed δ solver C (a i) (T i)) :
    Paid F a (fun i => expose solver (a i)) T := by
  choose D h b using (fun i => (w i).pre)
  choose v g l using (fun i => (w i).app)
  have x : Paid F a a T := .input
  have u : Budget T := fun i => (g i).one.trans (l i)
  have axes (j) : ((a j).1.1.1.1:ℝ) ≤ T j := (g j).size.trans (l j)
  have y := Fixed.var (F:=F) (X:=Opaque F × Desk F)
  have r := Fixed.var (F:=F) (X:=(Opaque F × Desk F) × ℕ)
  have num := y.fst.fst.fst.fst.enumerate (r.fst.fst.fst.snd.fst.get r.snd) a u axes
  have count := x.fst.fst.seq ((Segments.paid (fun i => (a i).1.1)).mono
    fun i => (Segments.rows (a i).1.1 (D i)).trans (b i))
  have mk := x.fst.seq ((paid_make (fun i => (a i).1) D (fun i => (w i).bands) h).mono b)
  have f : Fixed F (fun x : ℕ × ℕ => x.1+2*x.2+1) := by wireStep
  have costs := (num.fst.pair count.fst).seq (f.paid _ u)
  have ready : Paid F a (fun i => deck (a i).1) T :=
    (costs.pair x.fst.fst.fst.fst).pair mk.snd.snd
  exact (ready.pair x.snd).seq ((paid_extractAll _ e g).mono l)

end NR53.Wedge.Spin.Deferred.Thaw.Fast
