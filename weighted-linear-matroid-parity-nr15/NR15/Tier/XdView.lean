import NR15.Tier.XdMark
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

local notation "R" => route root y H₀
local notation "P" => Refill.File.pile y n
variable {l' : ℕ}

variable {root' : Fin n → Fin n} {z' : Cabinet F} {y' : Refill.File F}
  {c' : Fin n → Bool} {u₁ : Route F n Y'}
local notation "S" => route root' y' F₀

variable {z₀ : Cabinet F}

theorem mounted_view (idp : ∀ i, root (root i) = root i) (b : Binary root)
    (z : Kept (Refill.tag y n).Known r 0 β π p (Branched.signs color) T A₀)
    (t : respects root β) (cost : ∀ i, π i = y.table.2 i.val)
    (size : y.count = β.nodes) (blank : Blank β H₀)
    (c : Colored (physical (forestForm H₀ A₀)) color)
    (a : Mounted n y z₀) :
    ViewOf root y (forestForm H₀ A₀) color z₀ ∧
    (r = true → ∀ k < y.count, HalfOpen (route root y (forestForm H₀ A₀)) k) := by
  have f : (Refill.tag y n).Fresh 0 β.zone := by
    intro i v
    omega
  have d (k) (u : k < y.count) : Domain root y.tape k :=
    domains b z.taped t f (Nat.zero_le _) (by rw [Nat.zero_add,← size];exact u)
  have e := (z.routes size blank).1
  have g (k) (u : k < y.count) : Piece y (forestForm H₀ A₀) color r k :=
    pieces e f (fun i _ => cost i) (fun _ _ => rfl) (Nat.zero_le _)
      (by rw [Nat.zero_add,← size];exact u)
  have w (k) (u : k < y.count) := (g _ u).row (fun _ v => d _ (v.trans_lt u)) idp
    (painted c (fun _ a => g _ (a.trans u)))
  refine ⟨⟨a,fun _ a => (w _ a).1,?_⟩,fun v _ a => (w _ a).2 v⟩
  intro k u
  cases g _ u with
  | step h _ _ _ _ _ _ _ _ _ _ =>
    rw [known_pin (κ:=y.tape) h]
    exact h.pin


theorem viewed (a : Old.Source τ y r β π p σ J C W)
    (c : Mounted n y z) :
    ∃ H, ViewOf (Recording.label τ) y H (rowBits n y.rows) z ∧
      (replay τ y H).price 0 = π ∧ (replay τ y H).price y.count = p ∧
      (replay τ y H).basis y.count = W ∧
      (r = true → ∀ k < y.count, HalfOpen (replay τ y H) k) := by
  obtain ⟨T,A₀,H₀,g,m,_,v,_,f⟩ := a.book.saved
  have idp (i) : Recording.label τ (Recording.label τ i) = Recording.label τ i := by
    simp [Recording.label]
  have s : Colored (physical (forestForm H₀ A₀)) (rowBits n y.rows) := f.symm ▸ a.side
  obtain ⟨b,h⟩ := mounted_view idp (Phys.Reader.binary τ) (y:=y) g a.book.pairs a.cost
    a.book.size v s c
  exact ⟨_,b,funext (fun i => (a.cost i).symm),final_cost (y:=y) g.taped a.book.full
    a.book.size a.cost,(final_basis g.taped a.book.size).trans m,h⟩

end NR15.Radius
