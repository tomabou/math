import NR53.WideLabTicketUnder
import NR53.WideLabDocketRead
import NR53.WideLabTrialSelection

/-! The entering and outgoing switch at a current cut pivot determines one extra request. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q i : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut
variable {z : Sheet}
variable {a₀ : Raw}
open Agenda Pack
open Replace.Adaptive
variable {s : Script} {x y : Grid F}
variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Pack.Strip} {u : Mem ℕ} {δ : ℝ}
variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}
variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {z₂ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F n} {π₁ : Fin m → ℤ}
open Columns
variable {γ : V → Spin.Structure (Fin n)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}
variable {g₁ g₂ : V} {h₁ : ℕ}
open Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}
variable {u₀ u₁ : Assay F} {Λ : Set (Fin m)} {Z₁ : List (Fin n)}
  {A₁ : Form F (Fin n → F)} {f₁ : Module.Dual F (Fin n → F)}
variable {v₀ v₁ : Extension F}
variable {c₀ c₁ : Call F} {ε : Fin m ↪ Fin t}
open Circuit
variable {l₀ l₁ : List V} {Z₀ : List (Fin m)}
  {H H₀ : Form F (Fin m → F)} {G : Form F (Fin (Ledger.span n) → F)}
  {U₁ : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f₀ : Module.Dual F (Fin m → F)}
variable {w₁ d₁ t₁ : ℤ}
open Branched
variable {d₀ : Desk F} {a₁ : Agenda.Plan} {σ : Fin m → Bool}
  {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Recover.Tagged F (Fin n) (Fin p₁)}
  {Γ : V → Spin.Structure (Fin m)} {δ₀ : V → Act F m}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {n₀ : Notice F}

section
variable (v : Amend n₀ x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁ H k σ ξ)

include v

theorem Amend.tick (z : Shelved e B D P τ₀ ξ γ U₁ j₁ δ₀ Γ U₀) (g : V) :
    let t := base g + (γ g).nodes
    let b := (δ₀ g).pin
    let o := displace x₁ (κ.1+t)
    o < n₀.raw.count ∧ n₀.choices o = true ∧
    n₀.script.target o = edge (j₁ g) b (B.price g ∘ e) b ∧
    n₀.grade r p o = edge (j₁ g) b (B.side ∘ e) b ∧
    n₀.script.duration o = (n₀.lengths (j₁ g).val : ℤ) := by
  obtain ⟨a,b,c,h,d⟩ := v.base_at (g₁:=g) (t:=base g + (γ g).nodes)
    (mem_packet.mpr ⟨Nat.le_add_right _ _,le_rfl⟩)
  have w : n₀.desk.log.route.2.2 (B.rank g) = (j₁ g).val := by
    rw [Base.rank,v.maps.axis,v.close.stored.link.pos]
  have q := d.trans (decide_eq_true rfl)
  have u := v.close.addr (B.mem g)
  change n₀.desk.now (B.rank g) = _ at u
  have l := v.close.price (B.mem g) (v.close.mem g)
  change n₀.desk.fee (B.rank g) _ = _ at l
  dsimp only
  simp only [Notice.script,Script.target,Script.duration,Notice.grade,Notice.times,Notice.choices,
    tab_in _ _ a,Notice.test,Notice.make,b,Bool.false_or,q,h,w,Bool.false_eq_true,ite_false,
    ite_true,u,l,← v.close.tone (v.close.mem g),a,true_and]
  simp [edge,fees,hues,switch,pins,(z.both g).pin,v.maps.axis]

end

/-! Paired executions over full and endpoint grids interpolate each exact covector. -/
section
open Postorder.Split.Pages
variable {u₂ u₃ : Stubs F}
variable {rol : ℕ → Grid F → Grid F}
  {A₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {C : Matrix (Fin n) (Fin n) F}

def Rolled (rol : ℕ → Grid F → Grid F) (e : Fin m ↪ Fin n) (B : Base V n)
    (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (D : V → Act F n) (l : List V) : Prop :=
  ∀ b rows k, k < b → ∀ f : Module.Dual F (Fin m → F), Pull.Represents rows k f →
    Pull.Represents (rol b rows) k (f.comp (rollBack e B.sockets B U D l))

structure Inquiries (n₀ : Notice F) (e : Fin m ↪ Fin n) (B : Base V n)
    (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (D : V → Act F n) (l : List V) (κ ω : Replace.Packet F)
    (c₀ c₁ : Call F) (x y : Grid F) : Prop where
  large : ∀ o, o < n₀.raw.count → ∀ f : Module.Dual F (Fin m → F),
    Pull.Represents (logical n₀ m n κ ω).1 o f →
    (c₀.extend n₀.script.1 x).Knows o (f.comp (rollBack e B.sockets B U D l))
  small : ∀ o, o < n₀.raw.count → n₀.raw.route.high o = false →
    ∀ f : Module.Dual F (Fin m → F), Pull.Represents (logical n₀ m n κ ω).2 o f →
    (c₁.extend n₀.script.1 y).Knows o f

theorem inquiries (v : asRead n₀ n₀.raw.plan u₂ u₃ m n κ ω)
    (r : Rolled rol e B U₁ D l₁)
    (a : c₀.probe = rol n₀.raw.plan.1 (gathered n₀ n₀.raw.plan u₂ u₃).1)
    (b : c₁.probe = (gathered n₀ n₀.raw.plan u₂ u₃).2) :
    Inquiries n₀ e B U₁ D l₁ κ ω c₀ c₁
      (rol n₀.raw.count (logical n₀ m n κ ω).1) (logical n₀ m n κ ω).2 := by
  constructor
  · intro o h f q
    refine ⟨r _ _ _ h f q,?_⟩
    intro k p z
    change tip n₀.raw.plan k = o at z
    change Pull.Represents c₀.probe k _
    rw [a]
    apply r _ _ _ p
    intro i
    exact (v _ p i).1.trans (by rw [z];exact q i)
  intro o h l f q
  refine ⟨q,?_⟩
  intro k p z
  change tip n₀.raw.plan k = o at z
  change Pull.Represents c₁.probe k _
  rw [b]
  intro i
  exact ((v _ p i).2 (by rw [z]; exact l)).trans (by rw [z];exact q i)

/-! The replayed high and low trials refer to the same list of cut pivots and marked axes. -/
structure Registered (n₀ : Notice F) (x₁ : Agenda.Files) (r p : ℕ) (e : Fin m ↪ Fin n)
    (B : Base V n) (j₁ : V → Fin m) (γ : V → Spin.Structure (Fin n))
    (base : V → ℕ) (κ ω : Replace.Packet F) (Δ : Set (Fin m))
    (x₀ : Upper (Fin m)) (D : V → Act F n) (ρ : Fin m → Fin m)
    (π₁ : Fin m → ℤ) (H : Form F (Fin m → F)) (k : ℕ) (σ : Fin m → Bool)
    (ξ : Fin n → ℤ) (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (l : List V) (Z : List (Fin m)) (H₀ : Form F (Fin m → F))
    (c₀ c₁ : Call F) (x y : Grid F) : Prop
    extends Amend n₀ x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁ H k σ ξ where
  steps : Inquiries n₀ e B U D l κ ω c₀ c₁ x y
  high : Port c₀ e B l Z (contactForm B.sockets B U D l (Pad e H))
  low : LocalPort c₁ Δ H₀
  prepared : Pack.Checked m κ
  earlier : Pack.Checked n ω
  all : CutList l
  active : ∀ i, i ∈ Z ↔ i ∈ Δ

abbrev sessionAt (n₀ : Notice F) (m : ℕ) (c₀ c₁ : Call F) (x y : Grid F) :=
  n₀.script.session m (simulate n₀.script.1 n₀.choices c₀ c₁ x y)

def restoredTime (n₀ : Notice F) (j₁ : V → Fin m) (g : V) : ℤ :=
  n₀.lengths (j₁ g).val

end

end NR53.Wedge.Spin.Deferred.Ledger.Masks
