import NR15.Root.MdPreflight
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

variable {a N₁ H₁ M₁ Q₁ : ℕ} {f : Postorder.Split.Table} {p : Mem ℕ}
  {V U W₀ : Grid F} {g : Mem Bool}
  {F₁ : ι → Postorder.Split.Table} {p₁ : ι → Mem ℕ} {Q₀ Q₁₀ M₀ a₀ : ι → ℕ}
  {V₁ U₁ W₁ : ι → Grid F} {Y : ∀ i, List (Fin (X i).width)}
abbrev Result (F : Type) := Wave.Output F × Postorder.Split.Table × Mem ℕ
abbrev Receipt (F : Type) := (Shelf F × Postorder.Split.Table × Mem ℕ) × Flip.Board F

def answer (x : Wave F) (U : Grid F) : Result F := (boards x U,x.notes,x.mapAt)

def receipt (x : Wave F) (U W₀ : Grid F) : Receipt F :=
  let y := boards x U
  ((((((y.1.1.1.1,y.1.1.1.2.1,W₀),y.1.1.2),y.1.2),y.2.1,x.cut),x.notes,x.mapAt),y.2.2)

structure Close (x : Wave F) (N H a M Q : ℕ) (U W₀ : Grid F) : Prop where
  order : Order x.width N H a M Q x.job.refreshed x.notes x.mapAt
    (tip x U).2.1 (Marked x) x.flips
  eq : last x N H a U = W₀

structure Complete (x : Wave F) (f : Postorder.Split.Table) (p : Mem ℕ)
    (N H a M Q : ℕ) (V U W₀ : Grid F) (Z : List (Fin x.width)) (s l : ℕ) : Prop where
  opening : Open x f p N H a M Q V U
  conditions : Conditions x (supplyAt x f p) (f.1+1) Z N H s l
  closing : Close x N H a M Q U W₀

structure Funded (δ : ℝ) (x : Wave F) (f : Postorder.Split.Table) (p : Mem ℕ)
    (N H a M Q s : ℕ) (t : ℝ) : Prop extends CoversOpen δ x f p N H a M Q t where
  wave : Press.bill δ H s N ≤ t

def post (u : Payload F × Result F) : Only F :=
  let n := u.1.1.1.width
  let y := u.1.2
  let x := u.2.1.1.1.1
  onlyTicket n y.1 y.2.1 y.2.2.1 y.2.2.2 u.2.1.1.2 u.2.2.1 u.2.2.2 x.2.1 x.2.2

def output (u : (Payload F × Result F) × Grid F) : Receipt F :=
  let y := u.1.2.1
  ((((((y.1.1.1.1,y.1.1.1.2.1,u.2),y.1.1.2),y.1.2),y.2.1,u.1.1.1.1.cut),u.1.2.2),y.2.2)

theorem paid_all (e : 0 < δ)
    (v : ∀ i, Complete (X i) (F₁ i) (p₁ i) (N i) (H i) (a₀ i) (M₀ i) (Q₀ i)
      (V₁ i) (U₁ i) (W₁ i) (Y i) (S i) (L i))
    (y : ∀ i, Funded δ (X i) (F₁ i) (p₁ i) (N i) (H i) (a₀ i) (M₀ i) (Q₀ i) (S i) (T i)) :
    Paid F (fun i => access (brush (X i) (V₁ i)) (F₁ i) (p₁ i) (N i) (H i) (a₀ i) (M₀ i))
      (fun i => receipt (X i) (U₁ i) (W₁ i)) T := by
  let A := fun i => access (brush (X i) (V₁ i)) (F₁ i) (p₁ i) (N i) (H i) (a₀ i) (M₀ i)
  have q (i) := (v i).opening.limits (y i).toCoversOpen
  have b : Budget T := fun i => (q i).1
  have z := paid_open e (fun i => (v i).opening) (fun i => (y i).toCoversOpen)
  have g := Paid.input (F:=F) (a:=A) (T:=T)
  have m : Paid F A (fun i => (X i).flips) T :=
    (g.fst.fst.seq (Wave.paid_flipArg _ b (fun i => (q i).2))).snd
  have r : Paid F A (fun i => answer (X i) (U₁ i)) T :=
    z.seq ((brush_cost e U₁ (fun i => (v i).conditions)).mono (fun i => (y i).wave))
  have p : Fixed F (post (F:=F)) := by circuit
  have s := g.pair r
  have a := (s.thenFixed p b).pair (m.pair ((Fixed.bit false).paid _ b))
  have f : Paid F A W₁ T :=
    a.seq (((paid_sweep e (fun i => (v i).closing.order)
      (fun i => (tip (X i) (U₁ i)).2.2) (fun _ => false)).mono
      (fun i => (y i).before)).congr (fun i => (v i).closing.eq))
  have t : Fixed F (output (F:=F)) := by circuit
  exact (s.pair f).thenFixed t b

end NR15.Root.Pivot
