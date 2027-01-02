import NR15.Roll.Spread
import NR15.Roll.Tips
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Returning

open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}


open NR15.Root.Mid NR53.Branched.UpperFile Circuit
open Phys.Reader.Collect.Balance
open Postorder.Split
variable {r₁ r₂ : Fin n → Fin n} {b : Folio F} {i₀ : Refill.Repoint.Input}
  {board old : Flip.Board F} {M₁ N₁ : Mem (Front.Pile F)}
  {rol : ℕ → Grid F → Grid F} {s₀ : Fin n → Bool}

local notation "emb" => (Function.Embedding.refl (Fin n))
open Elim Crop Circuit NR53.Repair.Actual.Retie
variable {C P₀ : Matrix (Fin n) (Fin n) F} {T₀ : (Fin n → F) →ₗ[F] (Fin n → F)} {d₀ : Desk F}

variable {q₁ e₁ t t' w₁ w₂ : ℕ} {Y₁ : Grid F} {d₂ : Postorder.Split.Table}
  {J₁ : Mem (Bool × ℕ)} {R₁ : Mem ℕ} {tag₀ : Spin.Archive F (Fin n)}
open Contacts.Remap


def kind (a : Notice F) (o : ℕ) : Bool × ℕ :=
  let x := a.raw.route.high o
  (x,if x then a.raw.route.origin o else a.desk.now (a.boss o))

def keys (a : Notice F) (f : Postorder.Split.Table) : Mem (Bool × ℕ) :=
  tab (false,0) f.1 fun t => kind a (Runs.tip f t)

def formAt (tag₀ : Spin.Archive F (Fin n)) (v : Bool × ℕ) (i : Fin n) : F :=
  if v.1 then tag₀.past v.2 i else if i.val = v.2 then 1 else 0

structure Labels (B : Base V n) (D : V → Act F n) (κ : Replace.Packet F)
    (q : ℕ) (J : Mem (Bool × ℕ)) (X : Grid F) : Prop where
  row : ∀ t < q, ∀ i : Fin n, X t i.val = formAt (orderTag n κ) (J t) i
  high : ∀ t < q, (J t).1 = true → (J t).2 < κ.1
  low : ∀ t < q, (J t).1 = false → ∃ g : V, (J t).2 = (D g).pin.val

theorem kind_described (v : InputRules n₀ x₁ f j emb B B.axis (skeleton Γ)
    base κ ω Δ c D ρ π (forestForm M A₀) u σ π₀)
    (y : t < n₀.raw.count) :
    ((kind n₀ t).1 = true → (kind n₀ t).2 < κ.1) ∧
    ((kind n₀ t).1 = false → ∃ g : V, (kind n₀ t).2 = (D g).pin.val) := by
  rcases v.maps.cases_slot y with ⟨o,r,rfl⟩|⟨g,t,r,rfl⟩
  · have p : o < x₁.total := by rw [v.maps.files.total]; omega
    have d : n₀.raw.route.origin (Agenda.displace x₁ o) = o := by
      rw [v.maps.route,v.maps.files.origin_at p]
    have z : n₀.raw.route.high (Agenda.displace x₁ o) = true := by
      rw [Agenda.Layout.high,d,v.maps.route,v.maps.files.sizes]
      exact decide_eq_true r
    simp [kind,z,d,r]
  have h := (v.base_at r).2
  have m := h.2.2.1
  simp only [kind,h.1,m,Bool.false_eq_true,ite_false,false_implies,true_implies,true_and]
  exact ⟨g,v.close.addr (B.mem g)⟩

theorem described (v : InputRules b.notice b.orders b.lit b.cold emb B B.axis (skeleton Γ)
    base b.upper b.tape Δ c D ρ π (forestForm M A₀) u σ π₀)
    (w : b.width = n) (c₁ : Pack.Checked n b.upper) (c₂ : Pack.Checked n b.tape)
    (y : Uses n b.upper M₁) (z : Uses n b.tape N₁) :
    Labels B D b.upper b.raw.plan.1 (keys b.notice b.raw.plan) (b.probes M₁ N₁).1 := by
  have h := b.summaries v.maps w c₁ c₂ y z
  constructor
  · intro t a i
    rw [keys,tab_in _ _ a]
    refine (h t a i).1.trans ?_
    by_cases q : b.notice.raw.route.high (Runs.tip b.raw.plan t) = true
    · simp [formAt,logical,rise,kind,q,archiveRow]
    simp [formAt,logical,rise,kind,q,v.maps.link]
  · intro t a
    rw [keys,tab_in _ _ a]
    exact (kind_described v (v.maps.inside.sorted.blocks.room a)).1
  intro t a
  rw [keys,tab_in _ _ a]
  exact (kind_described v (v.maps.inside.sorted.blocks.room a)).2


end NR53.Wedge.Spin.Deferred.Nested.Returning
