import NR15.Root.MdPeriod
import NR15.Flag.GlassBasis
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Carve
open NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
variable {I : Type} {L : I → Set (Fin n)} {X : Set (Fin n)} {g : I}
   {χ : Fin n → Bool} {pick : ℕ → Prop} {b₀ : Mem Bool}
   {C P₀ X₀ : Matrix (Fin n) (Fin n) F}
   {E₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
   {c₀ d₀ : Upper (Fin n)} {ρ : Fin n → Fin n}
   {M M₀ : Form F (Fin n → F)}
local notation "zone" => Old.area n κ
local notation "point₀" => Old.pin n κ
local notation "full₀" => chain (Reel.step n κ) (fun _ => True) (Prod.fst κ)

def included (L : I → Set (Fin n)) (i j : Fin n) := ∃ g, i ∈ L g ∧ j ∈ L g

def band (L : I → Set (Fin n)) (K : Matrix (Fin n) (Fin n) F) :=
  Matrix.of fun i j => if included L i j then K i j else 0

def between (L : I → Set (Fin n)) (K : Matrix (Fin n) (Fin n) F) := K - band L K

def FixedOn (L : I → Set (Fin n)) (A : Matrix (Fin n) (Fin n) F) :=
  ∀ i j, A i j ≠ 0 → ∀ g, i ∈ L g ↔ j ∈ L g

theorem FixedOn.mul (v : FixedOn L A) (u : FixedOn L B) : FixedOn L (A*B) := by
  intro i j h g
  obtain ⟨k,x,y⟩ := Repair.mul_trace h
  exact (v i _ x g).trans (u _ j y g)

theorem FixedOn.id : FixedOn L (1 : Matrix (Fin n) (Fin n) F) := by
  intro i j h g
  obtain rfl : i = j := by_contradiction fun p => h (Matrix.one_apply_ne p)
  rfl

theorem FixedOn.indep (v : Forest.Block X A) (u : ∀ g, X ⊆ L g ∨ Disjoint X (L g)) :
    FixedOn L A := by
  intro i j h g
  rcases v.side h with rfl | ⟨w,z⟩
  · rfl
  rcases u g with p | p
  · exact iff_of_true (p w) (p z)
  exact iff_of_false (Set.disjoint_left.mp p w) (Set.disjoint_left.mp p z)

theorem FixedOn.commutes (v : FixedOn L A) (K : Matrix (Fin n) (Fin n) F) :
    band L (transport A K) = transport A (band L K) := by
  ext i j
  by_cases h : included L i j
  · obtain ⟨g,h,k⟩ := h
    rw [band,Matrix.of_apply,ite_eq_left (show included L i j from ⟨g,h,k⟩)]
    apply sub_eq_zero.mp
    rw [← Matrix.sub_apply,← transport_sub]
    by_contra z
    obtain ⟨p,q,x,y,w⟩ := transport_trace z
    have d : included L p q := ⟨g,(v i p x g).mp h,(v j q y g).mp k⟩
    exact w (by rw [Matrix.sub_apply,band,Matrix.of_apply,ite_eq_left d,sub_self])
  rw [band,Matrix.of_apply,ite_eq_right h]
  symm
  by_contra z
  obtain ⟨p,q,x,y,w⟩ := transport_trace z
  have d : included L p q := by_contradiction fun t => w (by rw [band,Matrix.of_apply,ite_eq_right t])
  obtain ⟨g,b,c⟩ := d
  exact h ⟨g,(v i _ x g).mpr b,(v j _ y g).mpr c⟩

theorem FixedOn.between_eq (v : FixedOn L A) (K : Matrix (Fin n) (Fin n) F) :
    between L (transport A K) = transport A (between L K) := by
  rw [between,between,v.commutes,transport_sub]

theorem under (r : Raw n χ κ D p₀)
    (u : ∀ t < κ.1, pick t → ∀ g, zone t ⊆ L g ∨ Disjoint (zone t) (L g))
    (w : l ≤ κ.1) :
    FixedOn L (chain (Reel.step n κ) pick l) ∧
    FixedOn L (chain (Reel.step n κ) pick l)⁻¹ := by
  induction l with
  | zero =>
    rw [Filtered.empty,inv_one]
    exact ⟨.id,.id⟩
  | succ t ih =>
    have b := ih (Nat.le_of_succ_le w)
    by_cases e : pick t
    · have a : t < κ.1 := w
      have one (x : Fin n → F) (d : ∀ i, x i ≠ 0 → i ∈ zone t) :
          FixedOn L (changeAt (point₀ t) x) := by
        refine .indep (X:=zone t) ?_ (u _ a e)
        rw [Forest.Block,changeAt,add_sub_cancel_left]
        intro i j q
        rw [Matrix.vecMulVec_apply] at q
        refine ⟨d i (left_ne_zero_of_mul q),?_⟩
        by_cases h : j = point₀ t
        · exact h.symm ▸ (r.proper w).pivot
        exact ((right_ne_zero_of_mul q) (Pi.single_eq_of_ne h _)).elim
      rw [taken e,Matrix.mul_inv_rev,Reel.step,invert_change (r.proper w).diag]
      exact ⟨b.1.mul (one _ (r.proper w).inside),(one _ (fun i h =>
        (r.proper w).inside i (by simpa using h))).mul b.2⟩
    rw [skipped e]
    exact b

theorem away (h : Forest.Block X A) (d : ∀ g, Disjoint X (L g))
    (K : Matrix (Fin n) (Fin n) F) :
    band L (transport A K) = band L K := by
  ext i j
  simp only [band,Matrix.of_apply]
  split
  next t =>
    obtain ⟨g,u,v⟩ := t
    have p : i ∉ X := Set.disjoint_right.mp (d g) u
    have q : j ∉ X := Set.disjoint_right.mp (d g) v
    rw [Thin.entry h p]
    have e : A j = (1 : Matrix _ _ F) j := funext fun a => h.outer (Or.inl q)
    change A j ⬝ᵥ K i = _
    rw [e,← Matrix.mulVec,Matrix.one_mulVec]
  rfl

theorem split (z : band L A = A) (u : band L B = 0) (v : K = A + B) :
    between L K = B := by
  have x : band L K = A := by
    ext i j
    have r := congrArg (fun C : Matrix (Fin n) (Fin n) F => C i j) z
    have q := congrArg (fun C : Matrix (Fin n) (Fin n) F => C i j) u
    simp only [band,Matrix.of_apply,Matrix.zero_apply] at r q ⊢
    rw [v,Matrix.add_apply]
    split <;> split at r <;> split at q <;> simp_all
  rw [between,x,v,add_sub_cancel_left]

theorem zero_band (v : ∀ g, ∀ i ∈ L g, ∀ j ∈ L g, A i j = 0) : band L A = 0 := by
  ext i j
  simp only [band,Matrix.of_apply,Matrix.zero_apply]
  split
  next h =>
    obtain ⟨g,x,y⟩ := h
    exact v g i x j y
  rfl

theorem total_band (v : ∀ i j, A i j ≠ 0 → included L i j) : band L A = A := by
  ext i j
  by_cases h : A i j = 0
  · simp [band,h]
  rw [band,Matrix.of_apply,ite_eq_left (v _ _ h)]

theorem outside (u : FixedOn L A)
    (v : band L B = B) (x : band L C = 0)
    (f : K = B + transport A C) :
    between L K = transport A C := by
  apply split v _ f
  rw [u.commutes,x]
  simp [Repair.transport]


end NR15.Root.Carve
