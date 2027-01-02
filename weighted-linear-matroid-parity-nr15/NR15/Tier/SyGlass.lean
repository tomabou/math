import NR15.Tier.SxIngest
import NR15.Root.MdGaze
import NR15.Root.MdProper
import NR15.Flag.GlassDesk

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r h n m l o j d W : ℕ}
  {T : Selection r}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}

variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F} {out : Rescan.Renew.Raise.Done F}

variable {J₀ : Matrix (Fin n) (Fin n) F}
open Branched.Rescan.Renew

variable {D₀ D₁ : Matrix (Fin n) (Fin n) F} {Y₀ Y₁ : FamilyOut F (Fin n)} {W' : (Fin n → F) →ₗ[F] (Fin n → F)}


open Branched.Rescan.Period
variable {z' : Cabinet F}


variable {K' : Matrix (Fin n) (Fin n) F}

variable {b' : ℕ} {book : Layout b' T n} {τ : Account n}

variable {w : Review.Data F}

variable {ν : Fin n → Prop} {V₁ V₂ : Matrix (Fin n) (Fin n) F}

open Branched.Reduce Branched.Reduce.Peel Branched.Restitch Phys.Bands
variable {I : Type} [Fintype I] {ν₀ : Reprice.Task I n}

open Phys.Reader.Collect.Splitter Postorder.Split.Pages Postorder.Split.Pages.Compressed
variable {L₀ : Roll.Layer F} {U : ℝ}

variable {y₀ : ι → Roll.Layer F} {x₀ : ι → Tableau F}
  {N₀ H₀ D₂ : ι → ℕ} [∀ i, NeZero (n₀ i)]

variable {N H : ℕ}

variable {z₀ : ι → Cabinet F} {u₀ : ι → Mem Bool} {l₀ m₀ : ι → Mem ℕ}
  {f₀ : ι → Mem ℤ} {d₀ : ι → ℕ}

open NR15.Root NR15.Flag Spin.Deferred.Nested
variable {o₀ : ι → Raise.Done F}

def snip (n d : ℕ) (out : Raise.Done F) : Glass.Form F :=
  let a := out.1.1
  let b := Slice.process n out.2.1 out.2.2.1 out.2.2.2 a.2.1 (fun _ => true) a.2.2
  ((n,d),out.2.1,tab 0 n id,b.2.1)

def packet (n d : ℕ) (labels : Mem ℕ) (out : Raise.Done F) : Glass.Pack F :=
  ((snip n d out,labels,out.1.2),out.2.2)

def ledger (n d : ℕ) (labels : Mem ℕ) (out : Raise.Done F) :=
  (packet n d labels out).file

structure Dossier (n d : ℕ) (out : Raise.Done F) (β : Spin.Structure (Fin n))
    (Q : Fin n → ℤ) (B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (O : Form F (Fin n → F)) : Prop where
  valid : d ≤ n
  kept : ∃ Y, Kept (orderTag n out.2.1).Known true 0 β
    (evalAt n out.1.2) Q (tones n d) Y B
  sound : Splice.Sound n out.2
  count : out.2.1.1 = β.nodes
  empty : Blank β O
  chart : Flip.Encodes out.1.1 (Spin.physical (forestForm O B)) (Branched.rowBits n d)

namespace Dossier
variable (e : Dossier n d out β Q B O)
include e

theorem raw : Slice.Raw n (Branched.rowBits n d) out.2.1 out.2.2.1 out.2.2.2 := by
  obtain ⟨_,t⟩ := e.kept
  have u := (Needles.straight (raw_kept t id) (raw_ripe β) (e.count.trans (raw_nodes _).symm)).1
  exact ⟨u,e.sound⟩

theorem all : Slice.Picked out.2.1.1 out.2.2.1 (fun _ => True) (fun _ => true) :=
  e.raw.picked ⟨fun _ _ _ _ _ _ _ _ _ _ _ => trivial⟩ (fun _ _ => iff_of_true rfl trivial)

theorem ordered (labels : Mem ℕ) :
    ∃ Y, Orders (ledger n d labels out) true 0 β
      (evalAt n out.1.2) Q (tones n d) Y B := by
  obtain ⟨Y,t⟩ := e.kept
  have g := e.raw
  have q := Slice.survey g e.all e.chart.color e.chart.alt e.chart.row
  have v := (t.routes e.count e.empty).1
  change ∃ Y, Spin.Routed (orderTag n out.2.1) (StoredAt n d (snip n d out).blocks)
      true 0 β (evalAt n out.1.2) Q (tones n d) Y B
  refine ⟨Y,v.map ?_⟩
  intro l h L V u a i x b j y
  let r := snip n d out
  have u₀ : Glass.Ordered r.width r.tape := Glass.Charts.laminar (n:=n) g
  rw [Glass.Form.read u₀ e.valid h.le b j.isLt]
  by_cases p : j.val < d
  · rw [ite_eq_left p,ite_eq_right (fun t => t.1.not_gt p)]
  rw [ite_eq_right p]
  have f := a i x j y
  by_cases m : (orderTag n out.2.1).Seen l i j
  · obtain ⟨v,w,c⟩ := m
    rw [if_pos (show (orderTag n out.2.1).Seen l i j from ⟨v,w,c⟩)] at f
    rw [ite_eq_right (fun t => t.2.2 v w c)]
    exact f
  rw [if_neg m] at f
  rw [ite_eq_left]
  · refine Eq.trans ?_ f
    change r.cross i.val j.val = Spin.physical ((orderTag n out.2.1).motion (forestForm O B) l) i j
    rw [Slice.travel g.tape _ h.le]
    exact (q.found i j l (by simp [Branched.rowBits,b]) ⟨h,trivial,
      (u i).mpr x,(u j).mpr y,fun k s _ c d => m ⟨k,s,c,d⟩⟩).2
  refine ⟨le_of_not_gt p,?_,fun _ p q => m ⟨_,p,q⟩⟩
  change tab 0 n id i.val ≠ tab 0 n id j.val
  rw [tab_in _ _ i.isLt,tab_in _ _ j.isLt,id_eq,id_eq]
  omega

end Dossier

end NR53.Repair.Actual.Middle.Veil
