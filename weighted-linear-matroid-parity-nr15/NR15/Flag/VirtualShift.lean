import NR15.Flag.VirtualRemote
import NR15.Flag.VirtualQueue
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit
open NR53.Branched NR53.Repair NR53.Repair.Actual NR53.Wedge NR53.Wedge.Spin
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Ledger.Columns NR15.Root.Weave
open Matrix Finset Skew Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n o k r t : ℕ} {b : Bool}
  {π π₁ p s : Fin n → ℤ} {ρ : Fin n → Fin n} {q : Fin n → ℕ}
  {α : Spin.Structure (Fin n)} {l : ℤ} {i j : Fin n}
  {c d : Upper (Fin n)} {κ : Archive F (Fin n)} {μ : Replace.Packet F}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

structure Shift (q : Fin n → ℕ) (c : Upper (Fin n)) (ρ : Fin n → Fin n)
    (π π₁ : Fin n → ℤ) : Prop where
  cut : ∀ i ∈ c.hidden, π₁ i = stretch π (ρ i) (-(q i:ℤ)) i
  real : ∀ i ∈ c.zone, i ∉ c.hidden → π₁ i = π i

def shift (q : Fin n → ℕ) (c : Upper (Fin n)) (ρ : Fin n → Fin n) (π : Fin n → ℤ)
    (i : Fin n) : ℤ :=
  if i ∈ c.hidden then stretch π (ρ i) (-(q i:ℤ)) i else π i

theorem shifted : Shift q c ρ π (shift q c ρ π) :=
  ⟨fun _ h => ite_eq_left h,fun _ _ h => ite_eq_right h⟩

theorem Shift.change {ρ' : Fin n → Fin n} {π' : Fin n → ℤ}
    (h : Shift q c ρ π π₁) (m : ∀ i ∈ c.zone, π' i = π i ∧ ρ' i = ρ i) :
    Shift q c ρ' π' π₁ := by
  constructor
  · intro i a
    obtain ⟨u,v⟩ := m i (c.hidden_subset a)
    rw [h.cut i a,v]
    simp only [stretch,u]
  intro i a b
  exact (h.real _ a b).trans (m i a).1.symm

theorem Shift.left (h : Shift q (.merge c d) ρ π π₁) (a : Disjoint c.zone d.zone) :
    Shift q c ρ π π₁ := by
  refine ⟨fun i u => h.cut i (.inl u),?_⟩
  intro i u v
  exact h.real i (.inl u) (fun z => z.elim v (fun b => Set.disjoint_left.mp a u (d.hidden_subset b)))

theorem Shift.right (h : Shift q (.merge c d) ρ π π₁) (a : Disjoint c.zone d.zone) :
    Shift q d ρ π π₁ := by
  refine ⟨fun i u => h.cut i (.inr u),?_⟩
  intro i u v
  exact h.real i (.inr u) (fun z => z.elim (fun b => Set.disjoint_right.mp a u (c.hidden_subset b)) v)

theorem Shift.adjusted (h : Shift q (.cut l α) ρ π π₁) (a : Room q r (.cut l α))
    (names : ∀ i ∈ α.zone, ρ i = j) (v : ∀ i ∈ α.zone, π i = p i) :
    ∀ i ∈ α.zone, π₁ i = stretch p j (-(r:ℤ)) i := by
  intro i u
  rw [h.cut i u,a.2 i u,names i u]
  simp only [stretch,v i u]

theorem Shift.fees (h : Shift q c ρ π π₁) (a : Room q r c)
    (v : Upper.Kept κ.Known b o c ρ π p s Q A)
    (e : c.FitsLeaves π s) : (place r c).FitsLeaves π₁ s := by
  induction v generalizing r with
  | @real _ α ρ π p s _ _ u =>
    exact e.congr (fun i m => ⟨(h.real i m (fun b => b)).symm,rfl⟩)
  | @cut _ α ρ π p s l j _ _ names f =>
    have u := h.adjusted a names f
    have f₀ : (Upper.cut l α).FitsLeaves π₁ s := by
      refine ⟨e.1,?_,e.2.2⟩
      intro i hi k hk
      have b := e.2.1 i hi k hk
      rw [f i hi,f k hk] at b
      rw [u i hi,u k hk]
      unfold stretch
      split <;> split <;> omega
    rw [place]
    split <;> exact f₀
  | merge _ _ d u w => exact ⟨u (h.left d) a.1 e.1,w (h.right d) a.2 e.2⟩
  | raise _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih ⟨h.cut,h.real⟩ a e
  | adjust _ _ u ih =>
    have z := ih (h.change (fun i a => ⟨(u i a).1,(u i a).2.2.2⟩)) a
      (e.congr (fun i a => ⟨(u i a).1.symm,(u i a).2.2.1.symm⟩))
    apply z.congr
    rw [zone]
    exact fun i a => ⟨rfl,(u i a).2.2.1⟩

theorem reposition {η : Archive F (Fin n)}
    (v : Spin.Kept κ.Known b o α π p s Q A) (h : α.nodes = 0)
    (f : ∀ i ∈ α.zone, π₁ i = π i) :
    Spin.Kept η.Known b k α π₁ p s Q A := by
  induction v generalizing k with
  | void => exact .void
  | pair d a t => exact .pair d (fun i v => (f i v).trans (a i v)) t
  | merge _ _ d u v =>
    rw [Structure.nodes,Nat.add_eq_zero_iff] at h
    exact .merge (u h.1 (fun i v => f i (.inl v))) (v h.2 (fun i v => f i (.inr v))) d
  | raise => simp [Structure.nodes] at h
  | adjust _ t e ih =>
    exact .adjust (ih h fun i u => (f i u).trans (e i u).1.symm) t
      (fun i v => ⟨rfl,(e i v).2⟩)

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

