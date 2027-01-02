import NR53.WideLabLedgerClosing
import NR53.WideLabTaskCatalogue
import NR53.WideLabEveryProgram

/-! A directory group is precisely the subset of the old cut sharing both grades with its current pin. -/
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
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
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
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}
open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Window F} {X₀ : J → Window F}
variable {d : Desk F} {w₀ : J → Desk F}
variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {D₀ H₀ : ℕ}

namespace Closing
variable (h₀ : Closing d e B D k σ H)

section

include h₀

theorem width : d.width = n := h₀.stored.link.size

theorem table : Visible d.screen e σ H := ⟨h₀.stored.link,h₀.board⟩

theorem mem (g : V) : pins D g ∈ B.area g := (h₀.valid g).held.current

theorem unique : Function.Injective (pins D) := by
  intro g h q
  exact B.eq (h₀.mem g) (q.symm ▸ h₀.mem h)

theorem addr (v : i ∈ B.area g) : d.now i.val = (pins D g).val := by
  obtain ⟨j,rfl⟩ := h₀.reach g v
  rw [Desk.now,h₀.stored.link.pos]
  exact (h₀.routed g j v).2

theorem yes (v : i ∈ B.area g) : d.marked i.val = true := (h₀.applies i).mpr ⟨g,v⟩

theorem root_at (i : Fin n) :
    Blocks.root d.directory i.val = true ↔ ∃ g, pins D g = i := by
  change tab false d.width d.home _ = _ ↔ _
  rw [tab_in _ _ (i.isLt.trans_eq h₀.width.symm),Desk.home,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨t,w⟩
    obtain ⟨g,v⟩ := (h₀.applies i).mp t
    exact ⟨g,Fin.ext ((h₀.addr v).symm.trans w)⟩
  rintro ⟨g,rfl⟩
  exact ⟨h₀.yes (h₀.mem g),h₀.addr (h₀.mem g)⟩

theorem price (v : i ∈ B.area g) (u : j ∈ B.area g) :
    d.fee i.val j.val = fees B g j := by
  rw [Desk.fee,h₀.owned g i v]
  exact (h₀.stored.localData g).matrix.price j u

theorem tone (v : i ∈ B.area g) :
    hues B g i = if d.bit i.val then 1 else -1 := (h₀.stored.sign g).sign i v

theorem band (v : i ∈ B.area g) :
    d.admitted i.val = true ↔
      fees B g i = fees B g (pins D g) ∧ hues B g i = hues B g (pins D g) := by
  rw [Desk.admitted,h₀.yes v,h₀.addr v,h₀.price v v,h₀.price v (h₀.mem g),
    h₀.tone v,h₀.tone (h₀.mem g)]
  cases d.bit i.val <;> cases d.bit (pins D g).val <;> simp

theorem boss_at (i : Fin n) : boss d.directory i.val = d.now i.val :=
  tab_in 0 d.now (i.isLt.trans_eq h₀.width.symm)

theorem group (g : V) (i : Fin n) :
    eligible d.directory i.val = true ∧ boss d.directory i.val = (pins D g).val ↔
      i ∈ B.area g ∧ fees B g i = fees B g (pins D g) ∧
        hues B g i = hues B g (pins D g) := by
  have h : eligible d.directory i.val = d.admitted i.val :=
    tab_in false d.admitted (i.isLt.trans_eq h₀.width.symm)
  rw [h,h₀.boss_at]
  constructor
  · rintro ⟨t,y⟩
    have a := t
    simp only [Desk.admitted,Bool.and_eq_true] at a
    obtain ⟨j,w⟩ := (h₀.applies i).mp a.1.1
    obtain rfl := h₀.unique (Fin.ext ((h₀.addr w).symm.trans y))
    exact ⟨w,(h₀.band w).mp t⟩
  rintro ⟨w,y⟩
  exact ⟨(h₀.band w).mpr y,h₀.addr w⟩

end

/-! Outside the pin itself, every admitted coordinate has the opposite physical side. -/
section

include h₀

theorem shade (v : i ∈ B.area g) :
    switch (pins D g) (hues B g) i = if rowAt d.directory i.val then 1 else -1 := by
  obtain ⟨j,rfl⟩ := h₀.reach g v
  change edge (B.axis g) (D g).pin B.side _ = if d.screen.flags _ then _ else _
  rw [← h₀.color g j v,h₀.table.flags_at,h₀.table.lit_at]
  rfl

theorem side (g : V) (i : Fin n) (v : i ∈ B.area g)
    (_ : fees B g i = fees B g (pins D g))
    (u : hues B g i = hues B g (pins D g)) (w : i ≠ pins D g) :
    rowAt d.directory i.val = !rowAt d.directory (pins D g).val := by
  have a := h₀.shade v
  have b := h₀.shade (h₀.mem g)
  simp only [switch,ite_eq_right w,u] at a b
  cases x : rowAt d.directory i.val <;> cases y : rowAt d.directory (pins D g).val <;>
    simp [x,y] at * <;> omega

theorem layout : Layout d.directory (pins D) B.area (fees B) (hues B) :=
  ⟨h₀.width,h₀.unique,h₀.root_at,h₀.mem,h₀.side,h₀.group⟩

end

/-! Each page descriptor and row volume is charged at the original wide scale. -/
section

include h₀

theorem access (g : V) :
    d.task.2.2 (pins D g).val =
      (((d.log.leaf (B.axis g).val).1.1,(B.axis g).val),d.room (B.axis g).val) := by
  change tab (d.visit 0) d.width d.visit _ = _
  rw [tab_in _ _ ((pins D g).isLt.trans_eq h₀.width.symm),Desk.visit,
    h₀.owned g _ (h₀.mem g)]

theorem size {r' U' : ℕ} (a : R.m ≤ r') (b : R.N ≤ U') (c : d.2.1.2 ≤ U')
    (u : 3*n+1 ≤ U') (v : tally σ + 2*Fintype.card V + 1 ≤ r')
    (k₀ : k + 1 ≤ r') : Sized d.task R (pins D) r' U' := by
  refine ⟨a,b,c,u,?_,?_⟩
  · rw [window_rows (x₀:=d.screen) rfl rfl,h₀.table.height]
    exact v
  intro g
  rw [h₀.access g]
  exact (Nat.add_le_add_right (h₀.stored.span g) 1).trans k₀

theorem charges {t : ℕ} (v : tally σ ≤ t) :
    (d.width:ℝ) ≤ (n+1:ℝ)*(t+1) ∧
      (d.screen.slots.1:ℝ) * (d.width+1:ℝ) ≤ (n+1:ℝ)*(t+1) := by
  rw [h₀.width,h₀.table.height]
  constructor
  · have : 0 ≤ (n+1:ℝ)*t := by positivity
    linarith
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (le_trans (Nat.cast_le.mpr v) (le_add_of_nonneg_right zero_le_one)) (by positivity)

end

end Closing

/-! The physical invocation satisfies the full labelled catalogue, without assuming an oracle for its leaves. -/
theorem Recipe.catalogue
    (a : Recipe B x C root s r p₁ D₀ H₀ stack d₀ τ₀ R ν P)
    (past : d.2 = prior r p₁ x stack (tables n r D₀ H₀ x))
    (h : Closing d e B D k σ H) :
    Catalogue d.task R ν (pins D) B.area (fees B) (hues B) (answers B D P)
      (H.pull (Crop.take F e)) := by
  refine ⟨h.layout,h.table.outside rfl,congrArg (fun a : ArchiveData F => a.1.2) past,
    a.book.apart,B.apart,a.book.valid,?_⟩
  intro g
  rw [h.access g]
  obtain ⟨b,_,_,_,_,_,u,_,_,v,w,y⟩ := a.load g
  rw [u,a.color] at w y
  refine ⟨P g,(D g).touched,B.price g,B.side,B.axis g,1,(D g).map,(D g).form,(D g).tight,
    ⟨h.valid g,(h.stored.localData g).matrix,rfl,v,?_,?_⟩,rfl,rfl,rfl⟩
  · simpa using w 1 (by decide)
  have eq : d.room (B.axis g).val = packet n r p₁ D₀ H₀ x stack (B.axis g) := by
    rw [Desk.room,Desk.index,past]
    rfl
  rw [eq]
  exact y 1

/-! Restrict the selected response and its vacuum to the surviving axes of the current state. -/
section
open Substitute Substitute.Pool
variable {δ : ℝ} {solver : Code F (Blocks.Task F) IDs}
  {c₀ r₂ U₂ : ℕ}

def selectedTags (solver : Code F (Blocks.Task F) IDs) (d : Desk F) (p₁ : ℕ) :=
  Pool.chosen p₁ (solver.run d.task).1

theorem select (y : UniformCover δ solver c₀)
    (h : Catalogue d.task R ν (pins D) B.area (fees B) (hues B) (answers B D P)
      (H.pull (Crop.take F e)))
    (t : Sized d.task R (pins D) r₂ U₂) :
    (∃ v, Every (remnant e B D P) Set.univ (selectedTags solver d p₁) v ∧
      vac (H.C v) ≠ 0) ∧ ((solver.run d.task).2:ℝ) ≤ c₀ * target δ r₂ U₂ := by
  obtain ⟨⟨b,q,n⟩,w⟩ := y h t
  refine ⟨⟨_,take_every e q,?_⟩,w⟩
  rw [H.natural,vac_push]
  exact n

def hit (solver : Code F (Blocks.Task F) IDs) (d : Desk F)
    (τ₀ : Fin n → Fin p₁ → Prop) (e : Fin m ↪ Fin n) : Set (Fin m) :=
  footprint (τ₀ ∘ e) (selectedTags solver d p₁)

/-! The deterministic oracle execution supplies both the physical support of the replacement and its root space proof. -/
set_option maxHeartbeats 750000 in
theorem Shelved.selected (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (h : Synced e B D c ρ π χ)
    (b : Upper.Build r₀ c ρ π τ χ Q A₀)
    (o : ∀ i, χ i % 2 = 1) (a : l₀.Nodup) (t : l₀.toFinset = univ)
    (x' : c.uniform χ) (y : ∀ g, (γ g).uniform B.side) (leg : Legal τ χ H)
    (alg : UniformCover δ solver c₀)
    (cat : Catalogue d.task R ν (pins D) B.area (fees B) (hues B) (answers B D P)
      ((forestForm H A₀).pull (Crop.take F e)))
    (sized : Sized d.task R (pins D) r₂ U₂) :
    ((solver.run d.task).2:ℝ) ≤ c₀ * target δ r₂ U₂ ∧
    let p := blend e c π₀ π
    let s := blend e c B.side χ
    let w := ∑ g, amounts B D g
    let fee := ∑ g, weights B D g
    let A := (chain z.base U₀ δ₀ l₀).trans A₀
    ∃ β x₀ Z₀ q t' P' A₁ B₀ E X K, Filled Γ c β univ ∧
      Replacement β c.hidden p s τ χ w fee Q A x₀ Z₀ q t' P' A₁ B₀ E X ∧
      Restored β c.hidden p s τ w fee H A Z₀ q K ∧ ∀ i, i ∈ Z₀ ↔ i ∈ hit solver d τ₀ e := by
  obtain ⟨⟨v₀,l₁,f₁⟩,price⟩ := select alg cat sized
  refine ⟨price,?_⟩
  obtain ⟨β,f,v⟩ := z.surface h b o a t
  have m := f.oriented b.separate x' (fun g => (z.shape g).uniform (y g))
    (h.hinged b z.original.odd o π₀)
  obtain ⟨x₀,Y,q,u,R,A₁,B₀,E,X,K,g,r,labels⟩ :=
    v.selected.complete (blend_odd z.original.odd o e c) f.off m leg l₁ f₁
  exact ⟨β,x₀,Y,q,u,R,A₁,B₀,E,X,K,f,g,r,labels⟩

end

end Ledger

end NR53.Wedge.Spin.Deferred
