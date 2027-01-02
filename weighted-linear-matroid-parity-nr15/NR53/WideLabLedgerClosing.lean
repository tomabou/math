import NR53.WideLabLedgerDeskInstructions

/-! The invocation includes only the recorded arrays and the scalar shape parameters. -/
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

theorem paid_task (a : J → Desk F) (h : Budget T)
    (q : ∀ i, ((a i).width:ℝ) ≤ T i)
    (u : ∀ i, ((a i).screen.slots.1:ℝ) * ((a i).width+1:ℝ) ≤ T i) :
    Paid F a (fun i => (a i).task) T := by
  let x := Fixed.var (F:=F) (X:=Desk F)
  let y := Fixed.var (F:=F) (X:=Desk F × ℕ)
  have n := Desk.fixed_width x
  have m := Desk.fixed_screen x |>.paid a h
  have k := n.payTab (.bit false) (Desk.fixed_home y.fst y.snd) a h q
  have j := n.payTab (.num 0) (Desk.fixed_now y.fst y.snd) a h q
  have z := n.payTab (.bit false) (Desk.fixed_admitted y.fst y.snd) a h q
  have f := m.seq (paid_flags _ h q)
  have table := m.seq (paid_grid _ h q u)
  have l := n.payTab (Desk.fixed_visit x (.num 0)) (Desk.fixed_visit y.fst y.snd) a h q
  exact (((n.paid a h).pair (k.pair (j.pair (z.pair f)))).pair table).pair
    ((x.snd.fst.snd.paid a h).pair l)

structure Closing (d : Desk F) (e : Fin m ↪ Fin n) (B : Base V n) (D : V → Act F n)
    (k : ℕ) (σ : Fin m → Bool) (H : Form F (Fin m → F)) : Prop where
  stored : Stored d.log e B D k
  valid : ∀ g, B.legal g (D g)
  routed : ∀ g i, e i ∈ B.area g → d.1.2.1 i.val < m ∧
    d.log.route.2.1 (d.1.2.1 i.val) = (D g).pin.val
  color : ∀ g i, e i ∈ B.area g → signs σ i = edge (B.axis g) (D g).pin B.side (e i)
  reach : ∀ g, B.area g ⊆ Set.range e
  board : Flip.Encodes d.1.2.2 (physical H) σ
  owned : ∀ g, ∀ i ∈ B.area g, d.item i.val = (B.axis g).val
  applies : ∀ i : Fin n, d.marked i.val = true ↔ ∃ g, i ∈ B.area g

/-! The original owner map and the current hidden labels agree on exactly the marked coordinates. -/
theorem Recipe.closing
    (a : Recipe B x C root s r p₁ D₀ H₀ stack d₀ τ₀ R ν P)
    (past : d.2 = prior r p₁ x stack (tables n r D₀ H₀ x))
    (u : Stored d.log e B D k) (z : Synced e B D c ρ π (signs σ))
    (now : ∀ i ∈ c.hidden, d.1.2.1 i.val = (ρ i).val)
    (y : Flip.Encodes d.1.2.2 (physical H) σ) :
    Closing d e B D k σ H := by
  have m (g : V) (i : Fin n) : d.item i.val = (B.axis g).val ↔ i ∈ B.area g := by
    rw [Desk.item,Desk.index,past,a.anchors.region]
    change (tables n r D₀ H₀ x).owners i.val = _ ↔ _
    rw [Branched.Rescan.Period.owner_at]
    exact a.verified.by_cut (a.anchors.cuts g).1
  have k₀ (i : Fin n) : d.index.virtualMask i.val = true ↔ ∃ g, B.axis g = i := by
    rw [Desk.index,past]
    exact (a.anchors.founded a.verified a.rows).mask i
  refine ⟨u,z.valid,?_,?_,?_,y,(fun g i => (m g i).mpr),?_⟩
  · intro g i v
    obtain ⟨_,_,t,w⟩ := z.hit g
    have r := (w.zone i).mp v
    rw [now _ (t.below r),u.link.label,w.pin i r]
    exact ⟨(ρ i).isLt,rfl⟩
  · intro g i v
    obtain ⟨_,_,_,w⟩ := z.hit g
    exact w.hue _ ((w.zone i).mp v)
  · intro g
    obtain ⟨_,_,_,w⟩ := z.hit g
    exact w.reach
  intro i
  rw [Desk.marked,Bool.and_eq_true,decide_eq_true_eq]
  have e : d.width = n := u.link.size
  rw [e]
  constructor
  · rintro ⟨h,t⟩
    obtain ⟨g,r⟩ := (k₀ ⟨_,h⟩).mp t
    exact ⟨g,(m g i).mp (congrArg Fin.val r.symm)⟩
  rintro ⟨g,v⟩
  rw [(m g i).mpr v]
  exact ⟨(B.axis g).isLt,(k₀ _).mpr ⟨g,rfl⟩⟩

end Ledger

end NR53.Wedge.Spin.Deferred
