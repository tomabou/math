import NR15.Split.Act
import NR15.Root.MdFolioMuted
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ} [NeZero n]
  {h : Pitch} {g f u : Part F n} {w : Fin p → ℤ}
  {N H a b M : ℕ} {c : Upper (Fin n)} {U : Finset ℕ}
  {tickets : vertices U → Ticket F n}
  {ρ : Fin n → Fin n} {π : Fin n → ℤ}


open NR15.Root.Solo NR53.Branched.Rescan.Period NR15.Flag.Macro NR15.Flag.Macro.Migrate
variable {I : Type} [Fintype I] [DecidableEq I] {q t : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {L : Prices r q} {task : Reprice.Task (Ordinary.Name p S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))}
  {D : I → Act F n} {book : Binder F} {side : EntryData F}

local notation "fo" => focus h i g.z
local notation "sc" => scale h i
local notation "col" => Lens.tone (fo) n
local notation "hotTape" => Lens.activeTape (fo) (sc)
local notation "cs" => Lens.coldStart (fo) (sc) g.shape U
local notation "frozenTape" => Lens.coldTape (fo) (sc)
local notation "initial" => Binder.initial (Prod.snd (Prod.snd (Lens.dressAt (fo) (sc) g.z))) F
local notation "startFee" => (fun j : Fin n => Lens.assign (fo) (sc) g.z.fee j.val)

open NR53.Branched.Rescan.Period.Bound NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR15.Flag.Glass

theorem quiet_reads {E E' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {K G : Form F (Fin n → F)} {i : Fin n}
    (r : ∀ x, E (basisElt F i * x) = basisElt F i * E x)
    (s : ∀ x, E' (basisElt F i * x) = basisElt F i * E' x)
    (eq : reads G E = reads K E') (v : ∀ j, Spin.physical G i j = 0) :
    ∀ j, Spin.physical K i j = 0 := by
  have z : G.val (axis F i) = 0 := axis_zero v
  intro j
  obtain ⟨y,h⟩ := E'.surjective (basisElt F j)
  have b : reads G E (basisElt F i * y) = 0 := by
    change vac (G.C (E (basisElt F i * y))) = 0
    rw [r,basisElt,Form.expand,z,map_zero,LinearMap.zero_apply,add_zero,map_mul,vac_gen,zero_mul]
  rw [eq] at b
  change vac (K.C (E' (basisElt F i * y))) = 0 at b
  rw [s,h,basisElt,basisElt,K.two] at b
  simpa [Spin.physical,Form.table] using b

theorem preserve_access {j' : ℕ} {I₁ : Type} [Fintype I₁] [DecidableEq I₁]
    {P : Parent F I₁ n m (mates (Branched.layout task))}
    {D' : I₁ → Act F n} {book' : Binder F}
    (pre : Config task A w L O D J S book j g)
    (post : Config task A w L P D' J S book' j' f)
    (v : Given task side g)
    (eq : reads f.medium (P.op D') = reads g.medium (O.op D))
    (outside : ∀ i ∉ f.shape.zone, f.fees i = g.fees i) :
    Given task side f := by
  have fee (i : Fin n) (u : i ∉ f.shape.zone) (z : i ∉ g.shape.zone) :
      f.endFee i = g.endFee i := by
    rw [post.history.outside _ u,v.outside _ z,outside i u]
  refine ⟨⟨post.legs.cover,post.history.space.pairs⟩,post.history.outside,?_,?_,?_,
    post.legs.blank,v.initial,v.marks,v.names⟩
  · rintro _ ⟨j,rfl⟩
    have s := pre.legs.right j
    have t := post.legs.right j
    have u := pre.history.build
    have a := post.history.build
    have h := (quiet_iff u.operator u.confined s g.edge).mpr (v.silent _ ⟨j,rfl⟩)
    exact (quiet_iff a.operator a.confined t f.edge).mp
      (quiet_reads (history_remote (O.historic pre.stock) _ (fun z => s (g.shape.hidden_subset z)))
        (history_remote (P.historic post.stock) _ (fun z => t (f.shape.hidden_subset z))) eq.symm h)
  · rintro _ ⟨j,rfl⟩
    exact (fee _ (post.legs.right j) (pre.legs.right j)).trans (v.zero _ ⟨j,rfl⟩)
  intro j
  exact (congrArg (· % 2) (fee _ (post.legs.left j) (pre.legs.left j))).trans (v.even j)


end NR15.Stairs
