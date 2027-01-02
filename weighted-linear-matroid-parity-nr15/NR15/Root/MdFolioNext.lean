import NR15.Root.MdFolioRecord
import NR15.Root.MdConfiguration
import NR15.Root.MdFolioSheet
import NR15.Root.MdStowed
import NR15.Root.MdCycleTones
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open scoped Classical symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {I : Type} [Fintype I] [DecidableEq I] {N H a b M m t u k : ℕ}
  {r p h : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
variable {B : Base I n} {D : I → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ : Fin n → ℤ}
  {Γ : I → Upper (Fin n)} {U : I → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : I → FamilyOut F (Fin n)} {l₀ : List I} {base : I → ℕ} {s σ : Fin n → Bool}
  {d c : Upper (Fin n)} {Q : FamilyOut F (Fin n)}
  {W K G : Form F (Fin n → F)} {ν : Replace.Packet F}
  {A₀ E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : List (Fin n)} {Δ : Finset (Fin n)}
local notation "emb" => Function.Embedding.refl (Fin n)

variable {g f : Part F n} {x : Folio F}

open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {z₁ : Shelf F} {p₁ : Mem ℕ} {r₁ : Fin n → Fin n}
  {m₀ m₁ : Mem ℕ} {y₁ : Grid F} 


variable {d₀ : ℕ} {q q₁ : Mem ℕ}
open NR15.Cedar
open NR15.Flag.Macro NR15.Flag.Macro.Migrate
open NR53.Branched.Rescan.Period
open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {e' : Fin n ≃ Fin n} {rel₀ rel₁ : Fin n → Fin n → Prop}
  {P₀ : Parent F I n k rel₀} {P₁ : Parent F I n k rel₁}
  {j₀ : ℕ} {log : Binder F} {old : Mem Bool}
open NR15.Root.Solo
variable {task t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {P₃ : Parent F I n k (mates (Branched.layout task))}
  {P₄ : Parent F I n k (mates (Branched.layout t₀))}
  {D₁ : I → Act F n}
variable {stub : TagBase F} {mask : Mem Bool} {M₀ M₁ : ℕ}

open NR53.Recovery.Mid.Fir
variable {active : Mem Bool} {flags : Mem ℕ}

open NR15.Root.Court NR15.Root.Tidy NR15.Root.Thin
variable {S₁ : Set I} {y : Ext F (Fin n → F)}

open NR53.Recovery.Mid.Fir.Fast NR53.Substitute NR53.Substitute.Pool
variable {solver : NR53.Recovery.Book.Solver F} {C : ℕ}

open NR53.Wedge.Spin.Deferred.Circuit
open NR53.Elim
variable {pin : Fin n → Fin n}
local notation "χ₀" => signs g.bits

open NR53.Repair.Actual.Retie

open NR53.Wedge.Spin.Deferred.Nested.Returning
variable {x' y' : Grid F} {q₀ : ℕ}
attribute [local instance] nonempty_world

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {k₁ m₂ : ℕ}
  {R₁ : Parent F I₀ n k₁ rel₁} {D₂ : I₀ → Act F n} {book₀ : Binder F}
  {moved : Upper (Fin n)} {leg : Branched.Layout p S n}
  {η : Fin n → ℤ} {echo : Flip.Board F} {z : Part F n}


structure Above (P : Parent F I n k rel₀) (R : Parent F I₀ n k₁ rel₁)
    (D : I₀ → Act F n) (book : Binder F) (m : ℕ) : Prop where
  before : R.now P.origin P.axis P.fees P.base.side book m D
  history : P.hold = R.op D
  charge : P.floor = R.charge P.origin P.fees
  bill : P.bill = R.due D

variable (above₁ : Above P₀ R₁ D₂ book₀ m₂)
include above₁

theorem Above.renew (a₀ : Upper.Align.Motion g.shape moved)
    (v : Fills P₀.pieces moved d univ) :
    R₁.now d P₀.axis (blend emb g.shape P₀.fees π) (blend emb g.shape P₀.base.side χ)
      book₀ m₂ D₂ ∧ R₁.charge d (blend emb g.shape P₀.fees π) = P₀.charge g.shape π := by
  have y := Parent.expose (π₁:=π) (χ₂:=χ) above₁.before P₀.cover v
  rw [← above₁.charge] at y
  unfold Parent.charge Ledger.blend at y ⊢
  rw [a₀.props.2.1]
  exact y

local notation "πpre" => blend emb g.shape P₀.fees g.fees
local notation "χpre" => blend emb g.shape P₀.base.side (signs g.bits)
local notation "Epre" => Ledger.chain P₀.base P₀.ops D P₀.stream
local notation "vi" => Nested.project leg z.shape Y

theorem Above.advance
    (a₀ : Upper.Align.Motion g.shape moved) (v : Fills P₀.pieces moved z.shape univ)
    (sx : Scene A w L J leg g.shape g.owner g.fees g.endFee (signs g.bits) g.offer g.op g.edge
      (P₀.op D) (P₀.charge g.shape g.fees))
    (sz : Scene A w L (J ∆ vi) leg z.shape z.owner (twist Y πpre) z.endFee (signs z.bits)
      z.offer z.op z.edge E η)
    (op : Nested.Restored z.shape P₀.axis z.owner g.shape.hidden πpre χpre g.endFee
      (∑ i, Ledger.amounts P₀.base D i) (∑ i, NR53.Wedge.Spin.Deferred.Ledger.weights P₀.base D i)
      g.edge ((Epre).trans g.op) Y z.endFee K)
    (display : Upper.Display true z.shape z.owner (twist Y πpre) z.endFee (twist Y χpre)
      z.offer z.op z.edge)
    (rest : Upper.Residue z.shape (twist Y πpre) (twist Y χpre) W)
    (eq : K = W.plus z.medium)
    (names : ∀ i ∈ z.shape.hidden, z.z.owner i.val = (z.owner i).val)
    (board : Flip.Encodes echo (Spin.physical W) z.bits)
    (col : signs z.bits = twist Y χpre) :
    ∃ D', R₁.now z.shape z.owner (twist Y πpre) (signs z.bits)
        (Binder.modify (book₀,z.z.owner,echo)) (m₂+1) D' ∧
      Change emb R₁.base D₂ D' W Y ∧
      Scene A w L (J ∆ vi) leg z.shape z.owner (twist Y πpre) z.endFee (signs z.bits)
        z.offer z.op z.edge (R₁.op D') (R₁.charge z.shape (twist Y πpre)) ∧
      account w L (J ∆ vi) S (R₁.due D') = account w L J S (P₀.due D) := by
  obtain ⟨stock,charge⟩ := above₁.renew (π:=g.fees) (χ:=signs g.bits) a₀ v
  have sig := signal_of_test sx.build.operator sx.build.confined.one op display rest eq
  have vis := sz.space.projected sig.separate sig.changes op.inside (S':=S) (W:=[])
    (fun i => by simp [leg.single])
  have rep := sx.real
  rw [Parent.op,above₁.history] at rep
  obtain ⟨D',act,chg,pr,fe,bal⟩ := Parent.after stock sig rep (Finset.Subset.refl _) vis names board
    (by rw [List.append_nil]; exact col)
  rw [List.append_nil] at act fe
  rw [charge] at fe bal
  refine ⟨D',act,chg,⟨sz.space,sz.build,sz.odd,sz.uniform,sz.legal,sz.outside,?_,pr⟩,?_⟩
  · rw [fe]
    exact sx.prices.pivot _ (Finset.Subset.refl _)
  have t := balance sx.prices (Finset.Subset.refl _) bal
  rw [List.append_nil,op.price] at t
  rw [t]
  simp only [Parent.due,above₁.bill]
  unfold Nested.account
  omega

variable {z' : Part F n} 
  (ans : Shown P₀ D j₀ g f z base log stub mask Δ x' y' Y)
  (q₀' : Claim P₀ D base g f mask Δ)
  (cfg : Config task A w L P₀ D J S log j₀ g)
include ans

omit above₁ in
theorem Shown.zones :
    g.shape.zone = z.shape.zone := by
  obtain ⟨_,m,v⟩ := ans.moves
  exact m.props.1.trans v.zone

include cfg q₀'

omit above₁ in
theorem Shown.same (i : Fin n) (h : i ∉ g.shape.hidden) : z.bits i = g.bits i := by
  have t : i ∉ Y := fun p => h (q₀'.hidden cfg.stock ((ans.sizes i).mp p))
  have e := congrFun ans.col i
  simp only [twist,t,ite_false,Ledger.blend,h] at e
  simp only [signs] at e
  split_ifs at e <;> simp_all

omit above₁ in
theorem Shown.seats : Seats task S z.shape z.bits := by
  refine ⟨cfg.legs.sub,ans.zones.symm.trans cfg.legs.cover,fun i => ?_,fun i => ?_⟩
  · rw [ans.same q₀' cfg _ (fun h => cfg.legs.left i (g.shape.hidden_subset h))]
    exact cfg.legs.color i
  rw [ans.same q₀' cfg _ (fun h => cfg.legs.right i (g.shape.hidden_subset h))]
  exact cfg.legs.blank i

set_option quotPrecheck false
local notation "leg₀" => (Branched.layout task).restrict cfg.legs.sub
local notation "sel" => J ∆ Nested.project (Branched.layout task) z.shape Y

set_option maxHeartbeats 1000000 in
theorem Shown.advance (op : Unfolded P₀ D g f z log mask Y W K)
    (v : Scene A w L (sel) (leg₀) z.shape z.owner z.fees z.endFee (signs z.bits)
      z.offer z.op z.edge E η)
    (b₀ : Flip.Encodes echo (Spin.physical W) z.bits) :
    ∃ D', Config task A w L R₁ D' (sel) S (Binder.modify (book₀,z.z.owner,echo)) (m₂+1) z ∧
      Change emb R₁.base D₂ D' W Y ∧
      Nested.account w L (sel) S (R₁.due D') = Nested.account w L J S (P₀.due D) := by
  obtain ⟨_,a₀,f₀⟩ := ans.moves
  have ds := op.display
  have lf := op.left
  rw [ans.prices] at v ds lf
  rw [ans.col] at ds lf
  have names (i) (h : i ∈ z.shape.hidden) : z.z.owner i.val = (z.owner i).val :=
    (ans.built.names i).trans (congrArg Fin.val (Refill.same_hidden ans.built.labels h))
  obtain ⟨D',r,c,e,t⟩ := above₁.advance a₀ f₀ cfg.history v op.transition ds lf op.table names b₀ ans.col
  rw [← ans.prices] at r e
  exact ⟨D',⟨ans.seats q₀' cfg,r,e⟩,c,t⟩

end NR15.Root.Cargo
