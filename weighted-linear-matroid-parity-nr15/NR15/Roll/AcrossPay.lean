import NR15.Roll.Across

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Shell

open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {x : Wave F} {V₀ : Mem (Pile F)} {Z₀ : List (Fin x.width)} {b₀ : Mem Bool}

open NR15.Root.Needles
variable {L : Hull.Layers} {M : ℕ}
local notation "χ₀" => Bands.colors n b₀
local notation "low₀" => Slice.heavy n κ b₀ (sort N H a)
local notation "high₀" => Slice.heavy n κ b₀ (sort N H b)
local notation "mid₀" => fun k => low₀ k ∧ ¬ high₀ k
local notation "zone" => Old.area n κ
local notation "sizeAt" => fun t => Finset.card (Bands.rows (χ₀) (zone t))
local notation "tip₀" => Hull.stop L
local notation "index₀" => Hull.block L

variable {V₁ : Grid F}
local notation "lit₀" => tags (scaleAt n κ b₀ D (sort N H a))
local notation "lit₁" => tags (scaleAt n κ b₀ D (sort N H b))
local notation "dusk" => overOnly (Prod.fst κ) (lit₀) (lit₁)

variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ h₀ M₀ : ι → ℕ} {l₀ m₀ : ι → Mem Bool}


open NR15.Root.Carve
variable {q₁ : ℕ} {q₀ : ι → ℕ}

omit [NeZero n]

theorem admit_zero (h : Match.Legal n N H M b₀ κ) : Perch.Admits n 0 N H M κ := by
  obtain ⟨i,h⟩ := h
  exact ⟨i,Perch.no_sort h⟩

theorem paid_across (δ₀ : 0 < δ)
    (v : ∀ i, Qualified (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i))
    (r₁ : ∀ i, q₀ i ≤ n₀ i) (r₂ : ∀ i, q₀ i ≤ H₀ i*H₀ i)
    (V : ι → Grid F) :
    Paid F (fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (V i),k₀ i,q₀ i)) (fun i => across (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (q₀ i) (a₀ i)
        (f i) (p i) (l₀ i) (V i)) (fun i => Slice.price δ (N₀ i) (H₀ i) (M₀ i)) := by
  let A := fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
    (V i),k₀ i,q₀ i)
  let T := fun i => Slice.price δ (N₀ i) (H₀ i) (M₀ i)
  let C := fun i => Slice.tally δ (N₀ i) (H₀ i) (2*H₀ i*M₀ i)
  have e₁ (i) := (v i).exact.estimate δ 0
  have w (i) := (v i).exact.valid.costly δ₀.le
  have s (i) : C i ≤ T i := le_add_of_nonneg_right (zero_le_one.trans (w i).1)
  have d (i) : Perch.budget δ (N₀ i) (H₀ i) (M₀ i) ≤ T i :=
    le_add_of_nonneg_left (zero_le_one.trans (e₁ i).high.one)
  have b : Budget T := fun i => (e₁ i).high.one.trans (s i)
  have x := Paid.input (F:=F) (a:=A) (T:=T)
  have z := x.fst.fst.fst
  have u := x.fst.fst.snd
  have f₀ : Fixed F (fun x : Only F × ℕ => loadOnly x.1 x.2) := by circuit
  have L (m : ι → ℕ) (h : Paid F A m T) :
      Paid F A (fun i => tags (loadOnly (A i).1 (m i))) T :=
    (x.fst.pair h).seq ((f₀.paid _ b).seq (paid_tags _ N₀
      (fun i => (e₁ i).cols) (fun i => (e₁ i).length) (fun i _ => (v i).exact.boundary)
      (fun i => (e₁ i).high.base_time.trans (s i)) (fun i => (v i).exact.funds.trans (s i))))
  have l := L k₀ x.snd.fst
  have j := L h₀ z.snd.snd.snd.fst
  have r := (u.snd.fst.fst.pair (l.pair j)).seq (paid_over b
    (fun i => (base_nat (e₁ i).length).trans ((e₁ i).high.base_time.trans (s i))))
  have y := (z.fst.pair (z.snd.snd.fst.pair z.snd.snd.snd.snd))
  have tm (i) : Match.Room (n₀ i) (f i).1 (T i) :=
    ⟨(w i).2.2.1.trans (d i),(w i).2.2.2.1.trans (d i),(w i).2.2.2.2.trans (d i)⟩
  have c := (z.fst.pair (u.snd.pair r)).seq
    (paid_compressed _ b (fun i => (w i).2.1.trans (d i)) tm)

  have c₁ := (z.fst.pair (u.snd.pair j)).seq
    (paid_compressed _ b (fun i => (w i).2.1.trans (d i)) tm)
  have bl := ((Fixed.bit true).paid (F:=F) A b)
  have g := (z.fst.pair x.snd.snd).pair z.snd.snd.fst
  have g₁ := (g.pair ((c₁.pair z.snd.snd.snd.snd).pair (bl.pair x.fst.snd))).seq
    ((Perch.paid_stroke δ₀ (fun i => admit_zero (v i).exact.wide.legal) r₁ r₂ (fun _ => true) V).mono d)
  exact (g.pair ((c.pair z.snd.snd.snd.snd).pair (bl.pair g₁))).seq
    ((Perch.paid_stroke δ₀ (fun i => admit_zero (v i).legal) r₁ r₂ (fun _ => true) _).mono d)


end NR15.Root.Shell
