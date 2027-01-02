import NR53.WideLabLedgerTransfer
import NR53.WideLabLedgerWitness
import NR53.WideLabLedgerTruncate
import NR53.WideLabUpperFactor
import NR53.DunlinLedgerChain

/-! Preserving the equality component uses the same pullback of both grades. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids} {flags : Mem Bool}
  {Y X : Type} {J : Type*} {T : J → ℝ}

section
variable {d : Patch F} {z : Palette} {y : Leaf F} {p₀ : Mem ℤ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}

theorem exact_at (e : Fin m ↪ Fin n) (p : Fin n → ℤ) (A : Form F (Fin n → F)) :
    (exactForm p A).pull (incl F e) = exactForm (p ∘ e) (A.pull (incl F e)) := by
  apply form_ext
  intro i j
  rw [at_entry,exactForm,exactForm,matrix_at,matrix_at,tightMatrix,tightMatrix,
    of_apply,of_apply,at_entry]
  rfl

theorem track_exact (e : Fin m ↪ Fin n) (p : Fin n → ℤ)
    (a b : Fin m) (A : Form F (Fin n → F)) :
    Tracks e (pairing (exactForm (edge (e a) (e b) p) A))
      (pairing (exactForm (edge a b (p ∘ e)) (A.pull (incl F e)))) := by
  rw [← edge_at,← exact_at]
  exact track_pair e _

/-! An aligned current bundle agrees with both old maps on the included exterior algebra. -/
structure Align (e : Fin m ↪ Fin n) (a : Fin m) (d : Act F n) (u : Act F m) : Prop where
  pin : d.pin = e u.pin
  full : Tracks e (d.op (e a)) (u.op a)
  tight : Tracks e d.tight u.tight

theorem Align.follow (w : Align e a₀ d₁ d₂)
    (p : Fin n → ℤ) (b : Fin m) (A : Form F (Fin n → F)) :
    Align e a₀ (d₁.replace p (e a₀) (e b) A)
      (d₂.replace (p ∘ e) a₀ b (A.pull (incl F e))) := by
  refine ⟨rfl,?_,?_⟩
  · rw [Act.full,Act.full,w.pin]
    exact (w.full.chain (track_turn e _ _)).chain (track_pair e A)
  simp only [Act.replace,w.pin]
  exact (w.tight.chain (track_turn e _ _)).chain (track_exact e _ _ _ A)

theorem off_at (e : Fin m ↪ Fin n)
    (w : ∀ i ∉ L, A.val (axis F i) = 0) :
    ∀ i ∉ e ⁻¹' L, (A.pull (incl F e)).val (axis F i) = 0 := by
  intro i h
  apply row_zero
  intro j
  rw [at_entry,w _ h]
  rfl

/-! Discarding exposed auxiliary axes preserves the entire local update history. -/
set_option maxHeartbeats 600000 in
theorem Path.restrict (h : Path L p s (e a₀) d₁) (u : L ⊆ Set.range e) :
    ∃ d₂ : Act F m, Path (e ⁻¹' L) (p ∘ e) (s ∘ e) a₀ d₂ ∧ Align e a₀ d₁ d₂ := by
  induction h with
  | initial z =>
    refine ⟨_,.initial (show a₀ ∈ e ⁻¹' L from z),rfl,?_,fun _ => rfl⟩
    simp only [Act.op,init,bundle_start]
    exact fun _ => rfl
  | @step d b l A _ g y a f ih =>
    obtain ⟨b,rfl⟩ := u g
    obtain ⟨d₂,r,j⟩ := ih
    have v := Crop.legal e a
    rw [stretch_at,edge_at,edge_at] at v
    exact ⟨_,.step r g y v (off_at e f),j.follow p b A⟩

/-! Store all cropped lower certificates over the same set of surviving coordinates. -/
section
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)

def answers (B : Base V n) (D : V → Act F n) (P : V → Tagged F (Fin n) (Fin p₁))
    (g : V) : Tagged F (Fin n) (Fin p₁) :=
  sent (P g) (B.price g) B.side (B.axis g) (D g).pin (D g).map (D g).form (D g).tight

def remnant (e : Fin m ↪ Fin n) (B : Base V n) (D : V → Act F n)
    (P : V → Tagged F (Fin n) (Fin p₁)) :=
  Crop.takeTags e (answers B D P)

structure Shelved (e : Fin m ↪ Fin n) (B : Base V n) (D : V → Act F n)
    (P : V → Tagged F (Fin n) (Fin p₁)) (τ₀ : Fin n → Fin p₁ → Prop)
    (π₀ : Fin n → ℤ) (γ : V → Spin.Structure (Fin n))
    (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (j₁ : V → Fin m) (δ₀ : V → Act F m) (Γ : V → Spin.Structure (Fin m))
    (U₀ : V → Op) : Prop where
  original : Original B P τ₀ π₀ γ U
  reach : ∀ g, B.area g ⊆ Set.range e
  entry : ∀ g, B.axis g = e (j₁ g)
  path : ∀ g, Path (e ⁻¹' B.area g) (B.price g ∘ e) (B.side ∘ e) (j₁ g) (δ₀ g)
  both : ∀ g, Align e (j₁ g) (D g) (δ₀ g)
  shape : ∀ g, Crop.Frame e (γ g) (Γ g)
  lower : ∀ g, Tracks e (U g) (U₀ g)
  loaded : ∀ g, Crop.Socket (τ₀ ∘ e) (remnant e B D P) g (Γ g) (π₀ ∘ e)
    (B.price g ∘ e) (B.side ∘ e) (j₁ g) (δ₀ g).pin (U₀ g) ((δ₀ g).op (j₁ g))

/-! The live lower certificates follow from the entry cards and the ledger alone. -/
set_option maxHeartbeats 900000 in
theorem Original.current (u : Original B P τ₀ π₀ γ U) (y : Lineage B D)
    (w : Synced e B D c ρ π χ) :
    ∃ j₁ δ₀ Γ U₀, Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀ := by
  have reach (g : V) : B.area g ⊆ Set.range e := by
    obtain ⟨_,_,_,v⟩ := w.hit g
    exact v.reach
  choose j₁ entry using fun g => reach g (B.mem g)
  have q (g : V) : Path (B.area g) (B.price g) B.side (e (j₁ g)) (D g) :=
    (entry g).symm ▸ y g
  choose δ₀ path both using fun g => (q g).restrict (reach g)
  have card (g : V) : Crop.Card τ₀ (P g) (B.area g) (e (j₁ g)) π₀ (B.price g)
      B.side (γ g) (U g) := (entry g).symm ▸ u.cards g
  have ans (g : V) : answers B D P g =
      fun J => send (P g J) (B.price g) B.side (e (j₁ g)) (e (δ₀ g).pin)
        ((D g).op (e (j₁ g))) (D g).tight := by
    rw [entry,← (both g).pin]
    rfl
  choose Γ U₀ h t d using fun g => (card g).truncate (reach g) u.odd
    (both g).full (both g).tight (path g).proper.held (ans g)
  exact ⟨j₁,δ₀,Γ,U₀,u,reach,fun g => (entry g).symm,path,both,h,t,d⟩

/-! Every step in a confined history commutes with a disjoint localized exterior operator. -/
section
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}

theorem confined_pairing (off : ∀ i ∉ L, A.val (axis F i) = 0) :
    Confined (pairing A) L := by
  refine confine (fun _ _ _ h => h.contract A) ?_ A.one ?_
  · intro i h x
    rw [pairing_apply,pairing_apply,basisElt,A.expand,off i h,map_zero,
      LinearMap.zero_apply,add_zero]
  intro x y m g
  have f : A.C y = y := by
    induction g with
    | unit => exact A.one
    | zero => exact map_zero _
    | add _ _ b c => rw [map_add,b,c]
    | scale r _ b => rw [map_smul,b]
    | left e _ b => rw [basisElt,A.expand,off _ e,map_zero,LinearMap.zero_apply,add_zero,b]
  have t : ∀ i ∈ L, ∀ j ∈ Lᶜ, A.val (axis F i) (axis F j) = 0 := by
    intro _ _ j h
    rw [A.skew,off j h,LinearMap.zero_apply,neg_zero]
  change A.C (x*y) = A.C x*y
  rw [m.factor g t,f]

theorem Path.commutes (h : Path L p s a d₁) (u : Disjoint L S)
    (m : WithinAxes G S) (v : Remote G S) (x) :
    G (d₁.op a x) = d₁.op a (G x) := by
  induction h with
  | initial _ => simp only [Act.op,init,bundle_start,LinearEquiv.refl_apply]
  | @step d b l A y mem _ _ off ih =>
    have f (i) (h : i ∈ Upper.turn d.pin b) : i ∉ S := by
      apply Set.disjoint_left.mp u
      rcases (Upper.turn_mem _ _ _ |>.mp h).2 with rfl|rfl
      · exact y.proper.held.current
      exact mem
    rw [Act.full,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      (confined_pairing off).commute u m v,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      away_toggle v m f,ih]

end

end

end

/-! The complete chain of cut operators intertwines inclusion, in any common list order. -/
section
variable {d : Patch F} {y : Leaf F} {p₀ : Mem ℤ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
namespace Shelved
variable (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)

section

include z

theorem zone (g : V) : (Γ g).zone = e ⁻¹' B.area g := by
  rw [← (z.shape g).zone,(z.original.cards g).zone]

theorem sep {i j : V} (h : i ≠ j) : Disjoint (Γ i).zone (Γ j).zone := by
  rw [z.zone,z.zone]
  exact Set.disjoint_left.mpr fun _ a c => Set.disjoint_left.mp (B.apart i j h) a c

def base (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀) : Base V m :=
  ⟨j₁,fun g => e ⁻¹' B.area g,fun g => B.price g ∘ e,B.side ∘ e,
    fun g => by rw [Set.mem_preimage,← z.entry];exact B.mem g,
    fun i j h => Set.disjoint_left.mpr fun _ a c => Set.disjoint_left.mp (B.apart i j h) a c⟩

theorem tracked (l : List V) :
    Tracks e (chain B U D l) (chain z.base U₀ δ₀ l) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons g l ih =>
    rw [chain,chain,z.entry]
    exact ((z.lower g).chain (z.both g).full).chain ih

end

/-! The cut chain commutes with every operator supported on an unrelated component. -/
section

include z

theorem fixedFunction (g : V) : Confined (U₀ g) (e ⁻¹' B.area g) := by
  rw [← z.zone]
  exact (z.loaded g).confined

theorem effect (g : V) :
    WithinAxes ((U₀ g).trans ((δ₀ g).op (j₁ g))) (e ⁻¹' B.area g) ∧
      Remote ((U₀ g).trans ((δ₀ g).op (j₁ g))) (e ⁻¹' B.area g) := by
  have k := z.fixedFunction g
  have w := (z.path g).proper.held
  exact ⟨k.inside.chain w.stays,k.remote.chain w.remote⟩

theorem pass {S : Set (Fin m)} (g : V) (sep : Disjoint (e ⁻¹' B.area g) S)
    (a : WithinAxes A₀ S) (b : Remote A₀ S) (x) :
    A₀ (((U₀ g).trans ((δ₀ g).op (j₁ g))) x) =
      ((U₀ g).trans ((δ₀ g).op (j₁ g))) (A₀ x) := by
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    (z.path g).commutes sep a b,(z.fixedFunction g).commute sep a b]

theorem pass_all {S : Set (Fin m)}
    (sep : ∀ g ∈ l₀, Disjoint (e ⁻¹' B.area g) S)
    (a : WithinAxes A₀ S) (b : Remote A₀ S) (x) :
    A₀ (chain z.base U₀ δ₀ l₀ x) = chain z.base U₀ δ₀ l₀ (A₀ x) := by
  induction l₀ generalizing x with
  | nil => rfl
  | cons g l ih =>
    rw [chain,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      ih (fun k m => sep k (List.mem_cons_of_mem _ m))]
    exact congrArg (chain z.base U₀ δ₀ l)
      (z.pass g (sep g (List.mem_cons_self ..)) a b x)

end

end Shelved
end

end Ledger

end NR53.Wedge.Spin.Deferred
