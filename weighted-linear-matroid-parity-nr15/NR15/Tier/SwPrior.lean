import NR15.Tier.SwHeight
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

structure Prior (τ : Reprice.Task X n) (y : Refill.File F) (r : Bool)
    (π : Fin n → ℤ) (J : Matrix (Fin n) (Fin n) F) (H₀ : Form F (Fin n → F))
    (m : ℕ) (β : Spin.Structure (Fin n)) (T : FamilyOut F (Fin n))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) : Prop where
  tape : Kept (Refill.tag y n).Known r 0 β π ((Old.replay τ y H₀).price m) (tones n y.rows) T A₀
  full : β.zone = Set.univ
  nodes : β.nodes = m
  pairs : respects (Recording.label τ) β
  fit : FitsInside β A₀ J
  basis : (Old.replay τ y H₀).basis m = mat A₀
  same : ∀ i j, (Old.replay τ y H₀).owner m i = (Old.replay τ y H₀).owner m j ↔ β.together i j

variable {init : Fin n → ℤ}

theorem prior_labels (z : Taped (orderTag n κ).Known r 0 β π p σ T A₀)
    (t : respects (Recording.label τ) β) (full : β.zone = Set.univ) (size : β.nodes = m)
    (i j : Fin n) : owner (Recording.label τ) κ m i = owner (Recording.label τ) κ m j ↔
      β.together i j := by
  have f : (orderTag n κ).Fresh 0 β.zone := by intro k u;omega
  have d (k) (u : k < m) : Domain (Recording.label τ) κ k :=
    domains (Phys.Reader.binary τ) z t f (Nat.zero_le _) (by rw [Nat.zero_add,size];exact u)
  rw [parts (fun _ => by simp [Recording.label]) d,← size,← Nat.zero_add β.nodes]
  refine ⟨?_,raised_together z t⟩
  rintro (h|h)
  · exact closed_pair (Phys.Reader.binary τ) z.built t (by rw [full];exact Set.mem_univ _) h
  exact z.past f (by rw [full];exact Set.mem_univ _) h

theorem take_prior (h : Old.Source τ y r α π p init J C W) (b : m ≤ y.count)
    (H₀ : Form F (Fin n → F)) : ∃ β T A₀, Prior τ y r π J H₀ m β T A₀ := by
  obtain ⟨T,A₀,A,e,u,_,z,_,v⟩ := h.book.saved
  have g := FitsInside.surface e.clean.built z
  rw [v] at g
  have k : m ≤ α.nodes := b.trans_eq h.book.size
  obtain ⟨β,q,U,B,y₁,x,j,t,a⟩ := clip e g h.book.pairs (Refill.odd _ _) k
  rw [h.book.full] at x
  have q₁ : y.price n m = q := by
    rw [← j,← Nat.zero_add β.nodes]
    exact funext fun i => previous y₁.taped (by intro k u;omega) (fun i _ => h.cost i) i
      (by rw [x];exact Set.mem_univ _)
  refine ⟨β,U,B,?_,x,j,t,a,?_,prior_labels y₁.taped t x j⟩
  · change Kept _ _ _ _ _ (y.price n m) _ _ _
    rwa [q₁]
  change basis n y.tape m = mat B
  rw [← j,← Nat.zero_add β.nodes,under y₁.taped];rfl

end NR15.Radius
