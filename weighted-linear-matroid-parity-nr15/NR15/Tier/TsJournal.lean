import NR15.Tier.TrJournal
import NR53.InitLabPeriodNormalize
import NR15.Root.MdPressed
import NR15.Root.MdBallot
import NR15.Root.MdStature
import NR53.InitLabPeriodShipping
import NR15.Tier.SvSizes

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
namespace Release

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {p s π : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F}
  {u v : Fin n → Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)} {z : Roll.Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
  {X : Set (Fin n)} {γ : Upper (Fin n)}

variable {m : Menu n}

open Branched.Rescan.Period

variable [NeZero n] {x : Cabinet F} {V : Grid F} {τ : Account n}
  {J : Matrix (Fin n) (Fin n) F}
  {H U : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {Y : H → FamilyOut F (Fin n)} {W : Set H}

open Spin.Fold Spin.Deferred.Mixed Spin.Deferred.Nested Branched
variable {r μ : Fin n → Fin n} {xs : List (Slip F (Fin n))} {ζ : Upper (Fin n)}

open Actual.Gauge Reduce.Peel
variable {R₀ : Reduce.Peel.State F} {fees : Mem ℤ} {κ : Replace.Packet F}

variable {l m₀ : ℤ}

open NR15.Tier.Track Postorder Branched.Restitch NR15.Root.Mid
variable {χ : Fin n → Bool} {q : Fin n → ℤ}
    {K₁ H₁ : Form F (Fin n → F)} {U₁ : Ext F (Fin n → F)}

open Postorder.Split Postorder.Split.Pages Postorder.Split.Pages.Compressed
open Branched.UpperFile Contacts.Remap
variable {a₀ depth₀ : ℕ} {V₀ : Grid F} {names : Mem ℕ} {virtual : Mem Bool}

open NR15.Root NR15.Root.Weave
variable {f : Fin n → Fin n}

variable {P₂ : FamilyOut F (Fin n)}
  {A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open NR15 Phys.Reader.Collect.Splitter Phys.Bands
variable {N₀ h₀ l₀ a₁ : ℕ}

variable {w₀ : ℕ}

variable {I₀ : Type*} {n₁ d₁ N₁ h₁ g₁ : I₀ → ℕ} {x₁ : I₀ → Cabinet F}
  {V₁ : I₀ → Grid F} {labels₁ : I₀ → Mem ℕ} {virtual₁ : I₀ → Mem Bool}
  [∀ i, NeZero (n₁ i)]

abbrev Statement (F : Type) := (Forest.Splice.Strip F × Mem (ℕ × F × F)) × Mem ℤ

def statement (n d : ℕ) (x : Cabinet F) : Statement F :=
  ((report n d x,(Observed.stack n x).2.1),(Observed.stack n x).2.2)

set_option maxHeartbeats 1100000 in
theorem paid_statement
    (e : ∀ i, Permission (n₁ i) (d₁ i) (N₁ i) (h₁ i) (g₁ i) (x₁ i)) :
    Paid F (fun i => Uncut.thin (x₁ i))
      (fun i => statement (n₁ i) (d₁ i) (x₁ i)) (fun i => time (N₁ i) (h₁ i)) := by
  let B := fun i => time (N₁ i) (h₁ i)
  have p := Paid.input (F:=F) (a:=fun i => Uncut.thin (x₁ i)) (T:=B)
  have c := fun i => (e i).source
  have b : Budget B := fun i => (e i).size.one
  have w : ∀ i, (n₁ i:ℝ) ≤ B i := fun i => (e i).size.linear
  have k := Observed.paid_trim c b (fun i => (e i).size.reader (c i)) w
    (fun i => (e i).size.packed (c i))
  have v : Paid F (fun i => Uncut.thin (x₁ i)) (fun i => (n₁ i,d₁ i)) B :=
    p.fst.fst.fst.fst.fst.congr (fun i => (c i).size)
  let a := fun i => Observed.stack (n₁ i) (x₁ i)
  have q := (v.fst.pair (v.snd.pair k)).seq (Observed.paid_bare n₁ d₁ a b w)
  have y := Canvas.paid (N:=N₁) (H:=h₁) (M:=fun i => Roll.depth (Roll.layer (x₁ i)))
    (fun i => parcel (n₁ i) (d₁ i) (x₁ i)) (fun _ => []) (fun i => (e i).verified.valid)
    (fun i => (Uncut.thin (x₁ i)).2) g₁ (fun i => (e i).verified.uses)
    (fun i => (e i).verified.bound) (fun i => (e i).canvas)
  have r := (q.pair p.snd).seq (y.mono (fun i => Bar.costs _ _ (h₁ i*h₁ i)))
  exact (r.pair k.snd.fst).pair k.snd.snd

abbrev Outward (F : Type) := Mid.Shelf F × (Postorder.Split.Table × Mem ℕ) × Mem (ℕ × F × F)

def outward (n d : ℕ) (x : Cabinet F) (v : Grid F) (labels : Mem ℕ) (virtual : Mem Bool) :
    Outward F :=
  (sheets n d x v labels virtual,(report n d x).2,(Observed.stack n x).2.1)

set_option maxHeartbeats 1300000 in
theorem paid_outward
    (e : ∀ i, Permission (n₁ i) (d₁ i) (N₁ i) (h₁ i) (g₁ i) (x₁ i))
    (V₁ : I₀ → Grid F) (labels₁ : I₀ → Mem ℕ) (virtual₁ : I₀ → Mem Bool) :
    Paid F (fun i => (Uncut.thin (x₁ i),V₁ i,labels₁ i,virtual₁ i))
      (fun i => outward (n₁ i) (d₁ i) (x₁ i) (V₁ i) (labels₁ i) (virtual₁ i))
      (fun i => time (N₁ i) (h₁ i)) := by
  let B := fun i => time (N₁ i) (h₁ i)
  let y := fun i => (Uncut.thin (x₁ i),V₁ i,labels₁ i,virtual₁ i)
  have p := Paid.input (F:=F) (a:=y) (T:=B)
  have s := p.fst.seq (paid_statement e)
  have v : Paid F y (fun i => (n₁ i,d₁ i)) B :=
    p.fst.fst.fst.fst.fst.fst.congr (fun i => (e i).source.size)
  let u := Fixed.var (F:=F) (X:=ℕ × ℕ)
  let z := Fixed.var (F:=F) (X:=(ℕ × ℕ) × ℕ)
  have m := v.seq (u.fst.payTab (.bit false) (z.snd.lt z.fst.snd)
    (fun i => (n₁ i,d₁ i)) (fun i => (e i).size.one) (fun i => (e i).size.linear))
  have q : Paid F y (fun i => rawBoard (n₁ i) (d₁ i) (V₁ i)) B :=
    v.fst.pair (m.pair p.snd.fst)
  have a := (q.pair s.fst.snd).seq ((Reduce.Peel.paid_output _).mono
    (fun i => (e i).size.area))
  exact (((a.pair s.snd).pair s.fst.fst.fst).pair p.snd.snd).pair
    (s.fst.fst.snd.pair s.fst.snd)

end Release
end NR53.Repair.Actual.Middle.Veil
