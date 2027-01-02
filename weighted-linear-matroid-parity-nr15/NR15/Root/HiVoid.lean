import NR15.Root.HiStill

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}

open NR53.Wedge.Spin.Fold
variable {f g : Replace.Packet F} {θ : Bool}

open NR15.Cedar
variable {o₀ : ℕ} {X : Tableau F} {I : Set ℕ}

open NR15.Laurel
variable {R : Request F} {ν : Reprice.Task (Ordinary.Name p S) m}

local notation "depthZ" => Prod.snd (Prod.fst (Prod.fst (Prod.fst (Prod.fst z))))
local notation "identity" => Function.Embedding.refl (Fin n)

open NR53.Phase
variable {B : Matrix (Fin n) (Fin n) F}

variable [NeZero n]

open NR53.Skew NR53.Skew.Hubs Matrix
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest
variable {D C G : Matrix (Fin n) (Fin n) F} {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {K₀ : Grid F} {root : Fin n → Fin n}

variable {H : Form F (Fin n → F)} {b₀ : ℕ}
  {β γ : Spin.Structure (Fin n)} {μ : Fin n → Fin n} {Q P : Fin n → ℤ}
  {z₀ : Cabinet F} {d₁ : Gap (Fin n)}
  {ν' : Reprice.Task (Ordinary.Name p S) n}
open NR53.Repair

open NR53.Phys.Reader.Collect.ByOwner NR53.Repair.Actual.Retie
variable {heads : Mem ℕ} {bit : Mem Bool} {Y : Grid F}

def voidJob (n : ℕ) (f : Replace.Packet F) (x : Tableau F) (bit : Mem Bool) (Y : Grid F) :
    Postorder.Job F := (boundPacket n f,x.2,bit,Y)

set_option maxHeartbeats 1000000 in
theorem unmarked (h : Kept (orderTag n f).Known false 0 α (leafValues n x) P
      (shades n x) P₀ A₀)
    (size : f.1 = α.nodes)
    (same : α.uniform (shades n x))
    (v : ∀ i : Fin n, bit i.val ≠ true) :
    ∃ q V B H D, Between (readColors n x) P q (mat A₀) (mat B) D ∧
      Kept (orderTag n (voidJob n f x bit Y).refreshed).Known true 0 α (leafValues n x) q
        (shades n x) V B ∧ Spin.Blank α H ∧
      forestForm H B = forestForm (silent F n) A₀ ∧
      (∀ i ∉ α.zone, q i = P i) := by
  let z := voidJob n f x bit Y
  let e : Fin n ≃ Fin z.width := Equiv.refl _
  have b : Postorder.Readable z e (leafValues n x) ∅ (forestForm (silent F n) A₀) :=
    ⟨fun i => rfl,fun i => iff_of_false (v i) id,fun _ u => u.elim⟩
  have c : (z.archive e).Span 0 z.count α.zone := by
    have g := h.taped.span
    rw [zero_add,← size] at g
    exact g
  have d : z.shape.Sound := Postorder.sound c
  have g := h.prepare silent_blank (b.feed d)
  obtain ⟨q,Q,B,H,D,y,l,t,m,v₀⟩ :=
    move_part (color:=readColors n x) g (b.initial α.zone) silent_legal
  obtain ⟨Q',A',g,u,w⟩ := tidy t (Retie.sign_odd _) same l
  refine ⟨q,Q',A',outerBlock α H,D,?_,Postorder.Job.again g,out_zero _ _,w.trans m,v₀⟩
  rw [u]
  exact y

set_option maxHeartbeats 1150000 in
theorem by_void (u : Imported τ α P heads x f M)
    (t : Branched.Twin (Branched.layout τ) (shades n x)) (e : Keyed α μ)
    (v : ∀ i : Fin n, bit i.val ≠ true)
    (eq : readable n x = Uncut.change C M) :
    ∃ Q D, Bridge τ μ P C x (voidJob n f x bit Y).refreshed α Q D := by
  obtain ⟨Z,A₀,H,h,m,b,x₀⟩ := u.saved
  have s := Forest.uniform t u.sites.zone.subset u.sites.closed
  obtain ⟨q,W,B,O,D,r,k,d,f₀,w⟩ := unmarked (Y:=Y) h u.size s v
  obtain ⟨a,c,j⟩ := rebind (side:=readColors n x) h.taped.built k.taped.built e r f₀ d b
  rw [m] at r
  refine ⟨q,D,e,u.sites.zone,r.keep,a,u.size,⟨W,B,k⟩,?_,fun i v => (w i v).trans (u.other i v)⟩
  rw [eq,Old.final_basis k.taped u.size,(r.pull.change C)]

end Logbook
end NR15.Root.High
