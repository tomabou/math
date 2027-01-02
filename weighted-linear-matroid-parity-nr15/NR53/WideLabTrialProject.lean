import NR53.WideLabCircuitCompiled
import NR53.WideLabCircuitActive
import NR53.WideLabCircuitScope

/-! Each upper branch either contains an entire cut or misses that cut. Add the two designated trial slots exactly in the first case. -/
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
open Circuit
variable {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
  {ε : Fin m ↪ Y₀} {slots : Slots V ε}
variable {ε₀ : Fin n ↪ Y₀} {slots₀ : Slots V ε₀}
variable {Λ : Set (Fin m)} {j₃ : Y₀} {K : Form F (Y₀ → F)}
  {g₀ : Fin m → F} {f₀ : Dual F (Y₀ → F)}
  {r₃ : Session F (Fin m)} {r₄ : ℕ → ℤ} {Δ : Set (Fin m)} {idx : ℕ}

structure ClosedCuts (e : Fin m ↪ Fin n) (B : Base V n) (L : Set (Fin m)) (S : Finset V) : Prop where
  inside : ∀ g ∈ S, ∀ i, e i ∈ B.area g → i ∈ L
  cover : ∀ i ∈ L, ∀ g, e i ∈ B.area g → g ∈ S

def augmented (e : Fin m ↪ Fin n) (slots : Slots V ε₀)
    (L : Set (Fin m)) (S : Finset V) : Set Y₀ :=
  {z | (∃ i ∈ L, ε₀ (e i) = z) ∨ ∃ g ∈ S, z = slots.dst g ∨ z = slots.src g}

theorem ClosedCuts.member (q : ClosedCuts e B Λ S₀)
    (u : j₃ ∈ augmented e slots₀ Λ S₀) (p : j₃ ∈ slots₀.cell B.area g) : g ∈ S₀ := by
  rcases u with ⟨i,h,rfl⟩|⟨b,k,rfl|rfl⟩
  · exact q.cover i h g ((slots₀.plain ..).mp p)
  · exact (slots₀.at_destination ..).mp p ▸ k
  · exact (slots₀.at_source ..).mp p ▸ k

theorem ClosedCuts.inscribed (q : ClosedCuts e B Λ S₀)
    (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (m : g ∈ S₀) : slots₀.cell B.area g ⊆ augmented e slots₀ Λ S₀ := by
  rintro z₀ (⟨i,h,rfl⟩|rfl|rfl)
  · obtain ⟨u,rfl⟩ := z.reach g h
    exact .inl ⟨u,q.inside g m u h,rfl⟩
  · exact .inr ⟨g,m,.inr rfl⟩
  · exact .inr ⟨g,m,.inl rfl⟩

/-! Only the local cuts affect the action on an augmented branch or the contact rows it reads. -/
theorem Isolated.component (u : Isolated slots₀ B U D) (g : V) :
    Quiet (slots₀.cell B.area g) (components slots₀ B U D g) := by
  rw [components,gate_serial]
  exact (u.old g).serial ((u.src g).serial ((u.body g).serial ((u.add g).serial (u.dst g))))

theorem ClosedCuts.silent (q : ClosedCuts e B Λ S₀)
    (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (i : Isolated slots₀ B U D) (a : l₀.Nodup) (b : l₀.toFinset = S₀) :
    Quiet (augmented e slots₀ Λ S₀) (stages slots₀ B U D l₀) := by
  rw [← i.stages a]
  apply Quiet.series
  intro g h
  exact (i.component g).more (q.inscribed z (by rw [← b];exact List.mem_toFinset.mpr h))

theorem ClosedCuts.read (q : ClosedCuts e B Λ S₀)
    (i : Isolated slots₀ B U D) (a : l₀.Nodup) (b : l₀.toFinset = S₀)
    (t : CutList l₁) (h : j₃ ∈ augmented e slots₀ Λ S₀) :
    (stages slots₀ B U D l₀).transfer (axis F j₃) =
      (stages slots₀ B U D l₁).transfer (axis F j₃) ∧
    (stages slots₀ B U D l₀).contact.val (axis F j₃) =
      (stages slots₀ B U D l₁).contact.val (axis F j₃) := by
  rw [← i.stages a,← i.stages t.nodup]
  by_cases o : ∃ g, j₃ ∈ slots₀.cell B.area g
  · obtain ⟨g,w⟩ := o
    have v : g ∈ l₀ := List.mem_toFinset.mp (b.symm ▸ q.member h w)
    have p := slots₀.cells_separate B.apart
    obtain ⟨x,y⟩ := Quiet.active i.component p a v w
    obtain ⟨x',y'⟩ := Quiet.active i.component p t.nodup (t.all g) w
    exact ⟨x.trans x'.symm,y.trans y'.symm⟩
  push Not at o
  obtain ⟨x,y⟩ := Quiet.idle_axis i.component (l:=l₀) (fun g _ => o g)
  obtain ⟨x',y'⟩ := Quiet.idle_axis i.component (l:=l₁) (fun g _ => o g)
  exact ⟨x.trans x'.symm,y.trans y'.symm⟩

/-! Projection of the delayed coordinate transfer back to the current width keeps all trial vectors within their original branch. -/
def rollBack (e : Fin m ↪ Fin n) (slots : Slots V ε₀) (B : Base V n)
    (U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (D : V → Act F n)
    (l : List V) :=
  (Crop.take F e).comp ((Crop.take F ε₀).comp (stages slots B U D l).transfer)

theorem ordinary (i : Fin m) :
    ε₀ (e i) ∈ augmented e slots₀ Λ S₀ ↔ i ∈ Λ := by
  refine ⟨?_,fun h => .inl ⟨i,h,rfl⟩⟩
  rintro (⟨j,h,k⟩|⟨g,_,k|k⟩)
  · exact e.injective (ε₀.injective k) ▸ h
  · exact (slots₀.newDst g ⟨e i,k⟩).elim
  · exact (slots₀.newSrc g ⟨e i,k⟩).elim

theorem ClosedCuts.roll (q : ClosedCuts e B Λ S₀)
    (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (i : Isolated slots₀ B U D) (a : l₀.Nodup) (b : l₀.toFinset = S₀)
    (h : j₃ ∈ augmented e slots₀ Λ S₀) :
    Deferred.supported Λ (rollBack e slots₀ B U D l₀ (axis F j₃)) := by
  intro j u
  have m : ε₀ (e j) ∉ augmented e slots₀ Λ S₀ := mt (ordinary _).mp u
  change (stages slots₀ B U D l₀).transfer (axis F j₃) (ε₀ (e j)) = 0
  rw [(q.silent z i a b).row _ m]
  exact supported.basis h _ m

theorem same_eval {A : Form F (Fin m → F)} {g h : Fin m → F}
    (u : Deferred.supported Λ g) (v : Deferred.supported Λ h)
    (w : ∀ i ∈ Λ, ∀ j ∈ Λ, A.val (axis F i) (axis F j) = H.val (axis F i) (axis F j)) :
    A.val g h = H.val g h := by
  simp only [Contacts.coordinates,dotProduct]
  refine sum_congr rfl ?_
  intro i _
  by_cases t : i ∈ Λ
  · apply congrArg (g i * ·)
    simp only [mulVec,dotProduct]
    refine sum_congr rfl ?_
    intro j _
    by_cases r : j ∈ Λ
    · exact congrArg (· * h j) (w i t j r)
    rw [v j r,mul_zero,mul_zero]
  rw [u i t,zero_mul,zero_mul]

end Ledger

end NR53.Wedge.Spin.Deferred
