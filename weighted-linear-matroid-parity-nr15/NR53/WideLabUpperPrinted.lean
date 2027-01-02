import NR53.WideLabUpperCropped
import NR53.ShrinkRead
import NR53.ShrinkRun

/-! Restore the visible shelf in physical row-first order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Matrix Finset Skew Wedge
variable {F : Type} [Field F] [DecidableEq F] {n m r p h d o : ℕ}
variable {x : Shrink F} {e : Fin m ↪ Fin n} {a : Addresses}
  {s : Fin n → Bool} {i j k : Fin m} {C : Matrix (Fin n) (Fin n) F}
  {π q : Fin n → ℤ} {m₀ : Bool} {α : Spin.Structure (Fin n)}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
variable {B : Form F (Fin m → F)} {b : Fin m → ℤ} {t₀ : Replace.Packet F} {y : Tableau F}
  {V : Set (Fin m)} {R : Mem (Grid F)} {D : Grid F}
open Front
open Spin.Crop
open Spin.Deferred
variable {c₁ : Upper (Fin n)} {c₂ : Upper (Fin m)} {ρ root : Fin n → Fin n}
  {ν root' : Fin m → Fin m}

theorem Refill.Labels.restrict (d : Refill.Labels root ρ c₁) (u : UpperFrame e c₁ c₂)
    (labels : ∀ i, e (root' i) = root (e i)) (names : ∀ i, e i ∈ c₁.hidden → e (ν i) = ρ (e i)) :
    Refill.Labels root' ν c₂ := by
  induction u with
  | real h =>
    apply h.pairs d
    intro i j a
    refine ⟨e.injective ((labels _).trans a.1),e.injective ((labels _).trans a.2.1),?_⟩
    intro k b
    have v : root (e k) = e i := (labels k).symm.trans (congrArg e b)
    exact (a.2.2 _ v).imp (fun h => e.injective h) (fun h => e.injective h)
  | cut _ h =>
    intro j m
    obtain ⟨r,t⟩ := d _ (h.mem.mp m)
    refine ⟨e.injective ((labels _).trans (r.trans (names _ (h.mem.mp m)).symm)),?_⟩
    intro k
    rw [h.mem,t,← labels,← labels,e.injective.eq_iff]
  | merge _ _ ih ik =>
    exact ⟨ih d.1 (fun i h => names i (.inl h)),ik d.2 (fun i h => names i (.inr h))⟩
  | rise _ _ ih => exact ih d names

set_option maxHeartbeats 1000000 in
theorem Assign.upperBuild (u : Assign x.1 e s) (f : Flip.Encodes x.2.1.1 C s)
    (m₁ : c₁.zone ⊆ Set.range e)
    (t : Upper.Kept (orderTag n x.2.2).Known m₀ 0 c₁ ρ (leafFees n x.2.1) q (signs s) P₀ A₀)
    (c : x.count = c₁.nodes) (b₁ : Spin.Blank c₁.full H₀)
    (v : Spin.physical (Spin.forestForm H₀ A₀) = C)
    (names : ∀ i, e i ∈ c₁.hidden → e (ν i) = ρ (e i)) :
    ∃ α' Q₀ G, UpperFrame e c₁ α' ∧
      Upper.Routed (orderTag m x.archive) (StoredAt m x.rows x.order.result)
        m₀ 0 α' ν (leafFees m x.table) (q ∘ e) (tones m x.rows) Q₀ G ∧
      Tracks e A₀ G ∧
      StoredAt m x.rows x.order.result x.count Set.univ (H₀.pull (incl F e)) := by
  obtain ⟨β,Q,G,y,k,_,a⟩ := upper_restrict u.slots t m₁ (sign_odd _) names
  have p := u.board f
  rw [u.rows_first] at p
  have w : signs s ∘ e = tones m x.rows := by
    change signs (s ∘ e) = _
    rw [u.rows_first];rfl
  rw [w,← u.fees] at k
  have g : x.archive.1 = β.nodes := c.trans y.nodes.symm
  have h := Ordered.upperRead p k g (y.full.blank b₁) ((a.physical H₀).trans
    (congrArg (fun B => Matrix.submatrix B e e) v))
  rw [u.ordered_eq]
  exact ⟨_,_,_,y,h.1,a,h.2⟩

/-! A complete new contracted shelf in physical order with its next tape. -/
namespace UpperFile
open Refill

def file (x : Shrink F) (a : Mem ℕ) : File F := (x.bundle,a)

structure Printed (x : Shrink F) (a : Mem ℕ) (e : Fin m ↪ Fin n)
    (c₁ : Upper (Fin n)) (root' ν : Fin m → Fin m) (q : Fin n → ℤ)
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (H₀ : Form F (Fin n → F)) (C : Matrix (Fin n) (Fin n) F)
    (c₂ : Upper (Fin m)) (Q : FamilyOut F (Fin m))
    (G : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F))
    (f : Fin m → Fin m) (T : Fin m → FamilyOut F (Fin m)) : Prop where
  frame : UpperFrame e c₁ c₂
  tracks : Tracks e A₀ G
  labels : Refill.Labels root' ν c₂
  leaves : c₂.FitsLeaves (leafFees m x.table) (tones m x.rows)
  count : x.count = c₂.nodes
  stays : Upper.Kept (orderTag m x.archive).Known true 0 c₂ ν
    (leafFees m x.table) (q ∘ e) (tones m x.rows) Q G
  contact : StoredAt m x.rows x.order.result x.count Set.univ (H₀.pull (incl F e))
  physical : Spin.physical (Spin.forestForm (H₀.pull (incl F e)) G) = C.submatrix e e
  top : Tops (file x a) (C.submatrix e e) root' (leafFees m x.table) (q ∘ e)
    x.count c₂.full G Q f T

theorem rebuild {a₀ : Mem ℕ} (u : Assign x.1 e s) (f : Flip.Encodes x.2.1.1 C s)
    (m₁ : c₁.zone ⊆ Set.range e)
    (t : Upper.Kept (orderTag n x.2.2).Known true 0 c₁ ρ (leafFees n x.2.1) q (signs s) P₀ A₀)
    (c : x.count = c₁.nodes) (b₁ : Spin.Blank c₁.full H₀)
    (v : Spin.physical (Spin.forestForm H₀ A₀) = C)
    (names : ∀ i, e i ∈ c₁.hidden → e (ν i) = ρ (e i))
    (labels : ∀ i, e (root' i) = root (e i)) (key : ∀ i : Fin m, a₀ i.val = (root' i).val)
    (lab : Refill.Labels root ρ c₁)
    (fee : c₁.FitsLeaves (leafFees n x.2.1) (signs s)) :
    ∃ c₂ Q G f T, Printed x a₀ e c₁ root' ν q A₀ H₀ C c₂ Q G f T := by
  obtain ⟨c₂,Q,G,y,g,t,z⟩ := u.upperBuild f m₁ t c b₁ v names
  have a := lab.restrict y labels names
  have b := y.fits fee m₁
  have w : signs s ∘ e = tones m x.rows := by
    change signs (s ∘ e) = _
    rw [u.rows_first];rfl
  rw [w,← u.fees] at b
  have j := c.trans y.nodes.symm
  have p := (t.physical H₀).trans (congrArg (fun B => Matrix.submatrix B e e) v)
  obtain ⟨f,T,d⟩ := upper_complete (x:=file x a₀) g key a b (fun _ _ => rfl)
    (fun _ _ => rfl) j (y.full.blank b₁)
  rw [p] at d
  exact ⟨_,_,_,_,_,y,t,a,b,j,g.kept,z,p,d⟩

end UpperFile

end NR53.Branched
