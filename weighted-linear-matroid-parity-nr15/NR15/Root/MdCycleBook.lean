import NR15.Root.MdCyclePath
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cycle
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Crop
open scoped symmDiff Classical
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B B' : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {i j a₀ b₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ Γ' : V → Upper (Fin n)} {U U' : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β β' : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F
local notation "Iso" => (Fin n → F) ≃ₗ[F] (Fin n → F)

variable {O O' : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E E' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w₀ : Fin p → ℤ} {L : Prices r h}
  {e e' : Fin n ≃ Fin n} {v w : Act F n} {X₀ : Set (Fin n)}
local notation "emb" => (Function.Embedding.refl (Fin n))
local notation "incl₀" => (incl F e.toEmbedding)

open NR53.Branched.Rescan.Period
variable {z₁ w₁ : Mem ℕ} {u : Ids} {p₀ : Mem ℤ}
    {v₀ : Leaf F} {r₁ : Ledger.Palette} {d₁ : Binder F}
    {ι : Type*} {Λ : ι → ℝ}

structure Indices (e : Fin n ≃ Fin n) (l₁ w₁ : Mem ℕ) : Prop where
  direct : ∀ i : Fin n, l₁ i.val = (e i).val
  back : ∀ i : Fin n, w₁ i.val = (e.symm i).val


def image (w : Mem ℕ) (u : Ids) : Ids := (u.1,tab 0 u.1 (fun k => w (u.2 k)))

def pigment (n : ℕ) (l w : Mem ℕ) (r : Ledger.Palette) : Ledger.Palette :=
  (tab false n (fun i => r.1 (l i)),image w r.2)

def remapGrid (l : Mem ℕ) (a b : Ids) (M : Grid F) : Grid F :=
  Ledger.index a (fun _ => 0) (fun i => Ledger.index b 0 (fun j => M (l i) (l j)))

def leaf (l w : Mem ℕ) (r : Ids) (y : Leaf F) : Leaf F :=
  let a := image w y.1.1.group
  let b := image w y.1.1.keys
  let p := Ledger.index a 0 (fun i => y.1.1.price (l i))
  let G := remapGrid l b a y.1.1.body
  let S := Ledger.index b false (fun i => y.1.2 (l i))
  let H := remapGrid l r a y.2
  ((((a,p),(b,G)),S),H)

def records (l w : Mem ℕ) (v : Log F) :=
  Ledger.index (image w v.list) (Ledger.empty F)
    (fun i => leaf l w (image w v.pigment.2) (v.leaf (l i)))

def log (n : ℕ) (l w : Mem ℕ) (v : Log F) : Log F :=
  (Ledger.identity n,pigment n l w v.pigment,image w v.list,records l w v)

def owner (n : ℕ) (l w : Mem ℕ) (d : Binder F) (i : ℕ) :=
  if Binder.marked d (l i) then w (Binder.item d (l i)) else n

def book (n : ℕ) (l w : Mem ℕ) (d : Binder F) : Binder F :=
  let t := d.2.2.2.2
  let z := tab 0 n (owner n l w d)
  let s : Tables := (t.1,z,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1,(fun _ => true),t.2.2.2.2.2.2.2.2)
  (log n l w d.1,d.2.1,d.2.2.1,d.2.2.2.1,s)

theorem written {Y : Type} {i : ℕ} (b : ∃ k < u.1, u.2 k = i) (x : Y) (g : ℕ → Y) :
    Ledger.index u x g i = g i := steps_at _ _ _ _ _ b

theorem erased {Y : Type} {i : ℕ} (b : ¬∃ k < u.1, u.2 k = i) (x : Y) (g : ℕ → Y) :
    Ledger.index u x g i = x := by
  suffices ∀ m, (¬∃ k < m, u.2 k = i) → steps u x g m i = x from this _ b
  intro m
  induction m with
  | zero => intros;rfl
  | succ m ih =>
    intro h
    rw [steps,scan,store_other _ _ (fun w : i = u.2 m => h ⟨_,Nat.lt_succ_self _,w.symm⟩)]
    exact ih (fun ⟨j,t,v⟩ => h ⟨_,Nat.lt_succ_of_lt t,v⟩)

theorem image_at (u : Ids) (w : Mem ℕ) (k : ℕ) (h : k < u.1) :
    (image w u).2 k = w (u.2 k) := tab_in 0 (fun k => w (u.2 k)) h

namespace Indices
variable (hi : Indices e z₁ w₁)
include hi

theorem listed {X₁ : Set (Fin n)} (p : Listed u X₀)
    (q : ∀ i, i ∈ X₁ ↔ e i ∈ X₀) : Listed (image w₁ u) X₁ := by
  obtain ⟨f,g⟩ := p
  refine ⟨f.trans (e.subtypeEquiv q).symm,?_⟩
  intro i
  change (e.symm (f i).val).val = _
  rw [image_at u w₁ i.val i.isLt,← g i,hi.back]

theorem roots (p : NR53.Names u (fun g => (B.axis g).val)) :
    NR53.Names (image w₁ u) (fun g => ((moveBase e B).axis g).val) := by
  obtain ⟨f,g⟩ := p
  refine ⟨f,fun i => ?_⟩
  rw [image_at u w₁ i.val i.isLt,← g i,hi.back]
  rfl

theorem hit (i : Fin n) (p : ∃ k < u.1, u.2 k = (e i).val) :
    ∃ k < (image w₁ u).1, (image w₁ u).2 k = i.val := by
  obtain ⟨k,b,q⟩ := p
  exact ⟨k,b,by rw [image_at _ _ _ b,q,hi.back,e.symm_apply_apply]⟩

theorem bit (r : Ledger.Palette) (i : Fin n) :
    (pigment n z₁ w₁ r).1 i.val = r.1 (e i).val := by
  change tab false n (fun k => r.1 (z₁ k)) i.val = _
  rw [tab_in _ _ i.isLt,hi.direct]

end Indices
end NR53.Wedge.Spin.Deferred.Nested.Cycle
