import NR15.Root.MdFolioRecord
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

open NR53.Branched.Reduce
open NR15.Tier.Track
variable {gate gate₀ : Set (Fin n) → Prop} {Λ Ξ : Set (Fin n)}

set_option quotPrecheck false

local notation "x₀" => dossier n g.z f.z log stub mask
local notation "fbGraph" => graph P₀ D g log
local notation "rol₀" => extendBy f g log
local notation "o₀" => cash (x₀).desk (fbGraph) (x₀).mask
local notation "call₀" => repoint n g.actual f.actual mask
local notation "upperCall" => (x₀).main g.piles f.piles (o₀) (rol₀)
local notation "lowerCall" => (x₀).ordinary g.piles f.piles f.z.board
local notation "fee₀" => blend emb g.shape P₀.fees g.fees
local notation "tone₀" => palette n g.lit
local notation "hue₀" => blend emb g.shape P₀.base.side (signs g.bits)
local notation "out₀" => imprint (x₀) g.piles f.piles f.z.board (fbGraph) (rol₀) (call₀)
local notation "key₀" => keys (x₀) g.piles f.piles f.z.board (fbGraph) (rol₀)


set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
theorem Reserve.display
    (v : Reserve P₀ base stub N H a b M₀ f active flags)
    (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
    (vh : Stowed g N H a b M)
    (pre : Scene A w L J leg g.shape g.owner g.fees g.endFee (signs g.bits) g.offer g.op g.edge
      (P₀.op D) (P₀.charge g.shape g.fees))
    (pairs : ∀ i, (P₀.pieces i).full.Pairs (mates leg))
    (past : History (mates leg) k P₀.origin P₀.axis P₀.fees P₀.base.side P₀.hold
      P₀.floor P₀.bill)
    (q : Claim P₀ D base g f mask Δ)
    (link : Guards P₀.pieces gate₀ gate Λ Δ Ξ) (vis : g.Echo gate₀ Λ) :
    ∃ z Y W K E η x y,
      Shown P₀ D j₀ g f z base log stub mask Δ x y Y ∧
      Unfolded P₀ D g f z log mask Y W K ∧
      z.Echo (fun L => gate L ∧ Disjoint L z.shape.hidden) Ξ ∧
      Scene A w L (J ∆ Nested.project leg z.shape Y) leg z.shape z.owner z.fees z.endFee
        (signs z.bits) z.offer z.op z.edge E η ∧
      ∀ T, Possible g.offer g.endFee g.edge (leg.removed T) ↔
        Possible z.offer z.endFee z.edge (leg.removed T) := by
  obtain ⟨y₀,ev,nz⟩ := q.hit
  obtain ⟨x,y,h₀⟩ := v.toDormant.verify st vh q
  have pr := pre
  rw [vh.fee] at pr
  have t : Upper.Kept (Resonant gate₀ Λ (orderTag n g.chart).Known) true 0
      g.shape g.owner g.fees g.endFee (palette n g.lit) g.offer g.op := by
    rw [← vh.fee];exact vis
  have a₀ : Spine g.shape g.root g.owner g.fees (palette n g.lit) := by
    rw [← vh.fee];exact ⟨vh.ok.labels,vh.ok.leaves,vh.ok.lasting⟩
  have p₁ : ∀ i ∉ g.shape.zone, needle g f i = i := by
    intro i z
    rw [needle,ite_eq_right (fun k => z (g.shape.hidden_subset k)),vh.ok.scope i z]
  have p₂ : ∀ i : Fin n, (call₀).2.2.1 i.val = true ↔ i ∈ P₀.origin.hidden := by
    rw [← v.covers.hidden P₀.cover]
    exact v.ready.ok.virtual
  obtain ⟨d,φ,Y,τ,U,C,V,W,E,η,r',r₀,s',cov,strong,mv,rate,cpt,sizes,chg,
    col,_,scene,_,pres,ok,_,_,board,blocks,tr,⟨K,rest,disp,left,eq,flip⟩,clr,num,
    echo,final,wr,file⟩ :=
    Scene.publishedSound (b:=x₀) (old:=f.z.board) (board:=fbGraph) (rol:=rol₀)
      (i₀:=call₀) (M₁:=g.piles) (N₁:=f.piles) (x':=x) (y':=y)
      pr P₀.data pairs st.1 P₀.cover past h₀ v.sites.label q.ready link t
      vh.ok.openAt (vh.times (f:=f) (mask:=mask) st v.clock) ev nz (v.areas st vh) vh.strong
      v.strong a₀ (fun _ k => ite_eq_right k) (v.maps st) p₁ vh.pair vh.fee
      (v.toDormant.graph_ok st vh) (v.fixed st vh) rfl (v.input vh mask) p₂ rfl
  have e₁ : palette n (x₀).lit = signs g.bits := vh.fee.symm
  rw [e₁] at col rest disp left flip
  rw [← col] at disp left
  let z : Part F n := ⟨out₀,(out₀).board.2.2,(x₀).notice.script.cuts,
    (x₀).notice.script.addresses (key₀),d,r₀,φ,twist Y fee₀,τ,s',U,C,V⟩
  refine ⟨z,Y,W,K,E,η,x,y,⟨h₀,clr,file,?_,ok,rfl,cov,mv,sizes,chg,rfl,col,final,wr⟩,
    ⟨rest,disp,left,eq,flip,board⟩,echo,scene,pres⟩
  obtain ⟨_,a',v'⟩ := mv
  have q₁ : g.shape.zone = d.zone := a'.props.1.trans v'.zone
  refine ⟨strong,?_,rate,cpt,blocks,tr,num,⟨_,file⟩⟩
  rw [←q₁]
  exact vh.pair

end NR15.Root.Cargo
