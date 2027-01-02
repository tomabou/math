import NR15.Root.MdBrushPay
noncomputable section
set_option autoImplicit false
namespace NR15.Root.Pivot
open NR53 NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Wedge.Recover

open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {n h s t m j d D i l k : ℕ} {T : ι → ℝ}
  {x : Wave F} {M : Mem (Pile F)} {Z : List (Fin x.width)}
  {sides₀ : Fin x.width → Bool} {root ρ : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π τ : Fin x.width → ℤ}
  {Q : FamilyOut F (Fin x.width)} {Δ : Set (Fin x.width)} {W : List (Fin x.width)}
  {A : Form F (Fin x.width → F)}
  {A₀ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {u y : Ext F (Fin x.width → F)} {w b : ℤ}
variable {N H S L P : ι → ℕ} {X : ι → Wave F} {B : ι → Mem (Pile F)} {G : ι → NR53.Job F}

open NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed
open NR53.Branched NR15.Flag.Panel


open NR15.Root.Mid NR15.Root.Slice NR15.Root.Tidy NR15.Root.Needles
abbrev Payload (F : Type) := (Wave F × Postorder.Split.Table × Mem ℕ) × ℕ × ℕ × ℕ × ℕ
variable {a N₁ H₁ M₁ Q₁ : ℕ} {f : Postorder.Split.Table} {p : Mem ℕ}
  {V U W₀ : Grid F} {g : Mem Bool}
  {F₁ : ι → Postorder.Split.Table} {p₁ : ι → Mem ℕ} {Q₀ Q₁₀ M₀ a₀ : ι → ℕ}
  {V₁ U₁ W₁ : ι → Grid F} {Y : ∀ i, List (Fin (X i).width)}
def access (x : Wave F) (f : Postorder.Split.Table) (p : Mem ℕ) (N H a M : ℕ) :
    Payload F := ((x,f,p),N,H,a,M)

def index (u : Payload F) : Only F :=
  onlyTicket u.1.1.width u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 u.1.1.old u.1.2.1 u.1.2.2
    u.1.1.board.2.1 u.1.1.board.2.2

def stock (x : Wave F) (f : Postorder.Split.Table) (p : Mem ℕ) : Needles.Stock F :=
  ((x.width,x.job.1),f,p)

def supplyAt (x : Wave F) (f : Postorder.Split.Table) (p : Mem ℕ) := (Needles.total (stock x f p)).columns

def number (x : Wave F) := (enumerate x.flips x.width).1

def order (x : Wave F) (f : Postorder.Split.Table) (p : Mem ℕ)
    (N H _a _M : ℕ) (U : Grid F) :=
  (((brush x U).inHand (supplyAt x f p),thin x.operand),H,N)

def first (x : Wave F) (f : Postorder.Split.Table) (p : Mem ℕ)
    (N H a : ℕ) (V : Grid F) :=
  sweep x.width N H a x.old f p x.board.2.1 x.flips true V

def tip (x : Wave F) (U : Grid F) := (boards x U).1.1.1

def last (x : Wave F) (N H a : ℕ) (U : Grid F) :=
  sweep x.width N H a x.job.refreshed x.notes x.mapAt (tip x U).2.1 x.flips false (tip x U).2.2

def Marked (x : Wave F) := fun i : Fin x.width => x.flips i.val = true

structure Open (x : Wave F) (f : Postorder.Split.Table) (p : Mem ℕ)
    (N H a M Q : ℕ) (V U : Grid F) : Prop where
  order : Order x.width N H a M Q x.old f p x.board.2.1 (Marked x) x.flips
  ready : Thin.Ready x.width N H a M (number x) x.old f p x.board.2.1 x.flips
  reveal : first x f p N H a V = U
  job : readJob (brush x U) N H a f p = x.job

structure CoversOpen (δ : ℝ) (x : Wave F) (f : Postorder.Split.Table) (p : Mem ℕ)
    (N H a M Q : ℕ) (t : ℝ) : Prop where
  before : Tidy.bill δ N H M Q ≤ t
  rows : Thin.Ready.Price δ N H a M (number x) ≤ t
  columns : Needles.demand (stock x f p) ≤ t

namespace Open
variable (e : Open x f p N₁ H₁ a M₁ Q₁ V U)
include e

theorem limits {t' : ℝ} (u : CoversOpen δ x f p N₁ H₁ a M₁ Q₁ t') :
    1 ≤ t' ∧ (x.width:ℝ) ≤ t' :=
  ⟨(e.ready.bound δ).1.trans u.rows,(e.ready.bound δ).2.1.trans u.rows⟩
end Open

theorem paid_open (e : 0 < δ)
    (v : ∀ i, Open (X i) (F₁ i) (p₁ i) (N i) (H i) (a₀ i) (M₀ i) (Q₀ i) (V₁ i) (U₁ i))
    (y : ∀ i, CoversOpen δ (X i) (F₁ i) (p₁ i) (N i) (H i) (a₀ i) (M₀ i) (Q₀ i) (T i)) :
    Paid F (fun i => access (brush (X i) (V₁ i)) (F₁ i) (p₁ i) (N i) (H i) (a₀ i) (M₀ i))
      (fun i => order (X i) (F₁ i) (p₁ i) (N i) (H i) (a₀ i) (M₀ i) (U₁ i)) T := by
  let A := fun i => access (brush (X i) (V₁ i)) (F₁ i) (p₁ i) (N i) (H i) (a₀ i) (M₀ i)
  have b : Budget T := fun i => ((v i).limits (y i)).1
  have w (i) := ((v i).limits (y i)).2
  have g := Paid.input (F:=F) (a:=A) (T:=T)
  have i₀ : Fixed F (index (F:=F)) := by circuit
  have z := g.fst.fst
  have m : Paid F A (fun i => (X i).flips) T :=
    (z.seq (Wave.paid_flipArg _ b w)).snd
  have f₀ : Paid F A U₁ T :=
    ((i₀.paid _ b).pair (m.pair ((Fixed.bit true).paid _ b))).seq
      (((paid_sweep e (fun i => (v i).order) V₁ (fun _ => true)).mono
        (fun i => (y i).before)).congr (fun i => (v i).reveal))
  have i₁ : Fixed F (fun u : Only F × Grid F => (u.1.1,u.2)) := by circuit
  have o := ((i₀.paid _ b).pair f₀).thenFixed i₁ b
  have j := (o.pair m).seq ((Thin.paid_gathered δ (fun i => (v i).ready) U₁).mono
    (fun i => (y i).rows))
  have j₀ : Fixed F (fun u : Wave F × Grid F =>
      (boundPacket u.1.width u.1.old,u.1.fee,u.1.live,u.2)) := by circuit
  have r : Paid F A (fun i => (X i).job) T :=
    ((z.pair j).thenFixed j₀ b).congr (fun i => (v i).job)
  have d₁ : Fixed F (fun u : Wave F × Grid F => (brush u.1 u.2).bareWave) := by circuit
  have d₂ := (z.pair f₀).thenFixed d₁ b
  have l₀ := ((z.fst.fst.fst.fst.pair r.fst).pair g.fst.snd).seq
    (Needles.paid_stock _ (fun i => (y i).columns))
  have k : Fixed F (fun u : Pages.Operand F => thin u) := by circuit
  have t := (z.fst.fst.fst.snd.fst.pair r).thenFixed k b
  exact ((d₂.pair l₀).pair t).pair (g.snd.snd.fst.pair g.snd.fst)

end NR15.Root.Pivot
