import NR53.WideLabHandPaid
import NR53.FlipLimit

/-! Combine the recovered real support and all reserved compulsory pairs in one mask. -/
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

open Circuit
variable {o₁ : Bool} {board : Flip.Board F} {i₁ j₂ : ℕ}
open Elim
variable {M₀ : Form F (Fin (span n) → F)} {y₁ y₂ : Fin (span n)}
open Branched.Rescan.Period.Hidden
variable {δ : ℝ} {X₁ : Type} [Fintype X₁] {τ₁ : Reprice.Task X₁ n}
  {W₀ : Fin n → Fin n → F} {M₁ : (Fin n → F) →ₗ[F] (Fin n → F)}
  {E₁ : (Fin n → F) ≃ₗ[F] (Fin n → F)} {board₀ : Flip.Board F}
variable {mask : Mem Bool} {x₁ : Desk F × Flip.Board F}
  {G₂ : Form F (Fin (span n) → F)} {σ' : Fin (span n) → Bool}
  {u₃ : Fin (span n)} {X₂ : List (Fin (span n))}
  {K₁ : Form F (Fin m → F)} {N η : ℕ} {n₀ r₂ η₀ N₀ : J → ℕ}
  {u₂ : J → Tables} {x₂ : J → Cabinet F} {b₂ : J → Flip.Board F}
  {d₂ : J → Desk F} {a₃ : Tables} {mask₂ : J → Mem Bool}

def selectedAt (d : Desk F) (mask : Mem Bool) (i : ℕ) :=
  (decide (i < d.width) && d.screen.visible i && mask (d.log.route.2.2 i))
    || d.reservedAt true i || d.reservedAt false i

def withdrawn (d : Desk F) (mask : Mem Bool) :=
  tab false (span d.width) (selectedAt d mask)

def wholeList (e : Fin m ↪ Fin n) (B : Base V n) (l : List V) (Z : List (Fin m)) :=
  Z.map (e.trans (original n)) ++ (B.sockets.positions l).reverse

namespace Closing
variable (h₀ : Closing d e B D k σ H)
include h₀

theorem real (v : ∀ i : Fin m, mask i.val = true ↔ i ∈ Z₀) (i : Fin (span n)) :
    (decide (i.val < d.width) && d.screen.visible i.val && mask (d.log.route.2.2 i.val)) =
      true ↔ i ∈ Z₀.map (e.trans (original n)) := by
  simp only [Bool.and_eq_true,decide_eq_true_eq,h₀.width,List.mem_map]
  constructor
  · rintro ⟨⟨b,t⟩,s⟩
    let j : Fin n := ⟨i.val,b⟩
    obtain ⟨k,m⟩ := h₀.table.seen (i:=j) t
    have f : (e k).val = i.val := congrArg Fin.val m
    rw [← f,h₀.stored.link.pos] at s
    exact ⟨k,(v k).mp s,Fin.ext f⟩
  rintro ⟨j,u,rfl⟩
  change ((e j).val < n ∧ d.screen.visible (e j).val = true) ∧
    mask (d.log.route.2.2 (e j).val) = true
  rw [h₀.stored.link.pos]
  exact ⟨⟨(e j).isLt,h₀.table.live j⟩,(v j).mpr u⟩

theorem mask_at (v : ∀ i : Fin m, mask i.val = true ↔ i ∈ Z₀) (l : CutList l₀)
    (i : Fin (span n)) :
    withdrawn d mask i.val = true ↔ i ∈ wholeList e B l₀ Z₀ := by
  rw [withdrawn,h₀.width,tab_in _ _ i.isLt,selectedAt]
  simp only [Bool.or_eq_true,h₀.real v,h₀.reserved,wholeList,List.mem_append,
    List.mem_reverse,B.sockets.contains]
  constructor
  · rintro ((p|⟨g,rfl⟩)|⟨g,rfl⟩)
    · exact .inl p
    · exact .inr ⟨g,l.all g,.inl rfl⟩
    exact .inr ⟨g,l.all g,.inr rfl⟩
  rintro (p|⟨g,_,u|u⟩)
  · exact .inl (.inl p)
  · exact .inl (.inr ⟨g,u.symm⟩)
  exact .inr ⟨g,u.symm⟩

end Closing

theorem real_iff (B : Base V n) (Z : List (Fin m)) (e : Fin m ↪ Fin n)
    (l : List V) (i : Fin m) :
    e.trans (original n) i ∈ wholeList e B l Z ↔ i ∈ Z := by
  rw [wholeList,List.mem_append,List.mem_map,List.mem_reverse,B.sockets.contains]
  constructor
  · rintro (⟨j,h,a⟩|⟨g,_,a|a⟩)
    · exact (e.trans (original n)).injective a ▸ h
    · exact (disjoint_slots true (B.axis g) ⟨e i,a⟩).elim
    exact (disjoint_slots false (B.axis g) ⟨e i,a⟩).elim
  exact fun v => .inl ⟨i,v,rfl⟩

end Ledger
end NR53.Wedge.Spin.Deferred
