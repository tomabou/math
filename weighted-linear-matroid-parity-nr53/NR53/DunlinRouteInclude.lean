import NR53.DunlinChainAway
import NR53.WideLabLedgerTransfer
import NR53.DunlinPatchMarked

/-! A selected list of flips commutes with coordinate inclusion. The empty and nonempty cases use the same orientation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F]
  {n m t : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {g h : V} {l l' : List V} {B : Base V n} {D D' : V → Act F n}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L S : Set (Fin n)} {a b i j : Fin n} {p s : Fin n → ℤ}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {A Z : Form F (Fin n → F)} {G R : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {H : Form F (Fin m → F)} {Y : List (Fin m)}
  {x : Ext F (Fin n → F)} {X : List (Fin n)}
open Crop
variable [Fintype V] {c : Upper (Fin m)}
  {ρ : Fin m → Fin m} {π χ p₀ s₀ : Fin m → ℤ}
  {k j₀ : Fin m}
variable {E E' B₀ B₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {z : Ext F (Fin m → F)} {W Y₀ Y₁ : List (Fin m)}
  {M N : Form F (Fin m → F)} {φ : Fin m → Fin m} {w b₁ : ℤ}
  {Q : FamilyOut F (Fin m)}

theorem teleport_all (e : Fin m ↪ Fin n) (Y : List (Fin m)) :
    Tracks e (toggle F (Y.map e)) (toggle F Y) := by
  induction Y with
  | nil => exact fun _ => rfl
  | cons i Y h => exact h.chain (teleport e i)

theorem push_injective (e : Fin m ↪ Fin n) :
    Function.Injective (push (incl F e)) :=
  Function.LeftInverse.injective (g:=push (take F e)) (take_push e)

theorem chain_out (d : Synced e B D c ρ π χ)
    (u : ∀ g, Confined (U g) (B.area g))
    (t : Tracks e (chain B U D l) E)
    (off : ∀ i ∈ Y, i ∉ c.hidden) (z : Ext F (Fin m → F)) :
    E ((toggle F Y).symm z) = (toggle F Y).symm (E z) := by
  have miss : ∀ g ∈ l, ∀ i ∈ Y.reverse.map e, i ∉ B.area g := by
    rintro g _ i h
    obtain ⟨a,b,rfl⟩ := List.mem_map.mp h
    exact fun r => off a (List.mem_reverse.mp b) ((d.hidden a).mpr ⟨g,r⟩)
  apply push_injective e
  rw [Spin.inverse,Spin.inverse,← t,← teleport_all e,chain_toggle u d.valid miss,t,teleport_all e]

/-! The nested change of addresses is the composition of the actual retained-coordinate embeddings. -/
section
open NR53.Branched
open scoped symmDiff
variable {r p₁ : ℕ} {S T : Selection r} {J V₀ : Selection p₁}
  {τ : Reprice.Task (Ordinary.Name p₁ S) m}
  {τ' : Reprice.Task (Ordinary.Name p₁ T) t}
  {a₀ : Layout p₁ S m} {K : Mat F r p₁}
  {G₀ G₁ : Ext F (Fin t → F) ≃ₗ[F] Ext F (Fin t → F)}

theorem nested (f : Fin t ↪ Fin m) (e : Fin m ↪ Fin n) (z : Ext F (Fin t → F)) :
    push (incl F e) (push (incl F f) z) = push (incl F (f.trans e)) z := by
  have w (x : Fin t → F) : incl F e (incl F f x) = incl F (f.trans e) x := by
    have eq : (incl F e).comp (incl F f) = incl F (f.trans e) := by
      apply (Pi.basisFun F (Fin t)).ext
      intro i
      rw [Pi.basisFun_apply]
      change incl F e (incl F f (axis F i)) = incl F (f.trans e) (axis F i)
      rw [incl_axis,incl_axis,incl_axis];rfl
    exact LinearMap.congr_fun eq _
  induction z using Wedge.induction with
  | scalar => simp
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]
  | left a x h => rw [map_mul,map_mul,map_mul,h,push_gen,push_gen,push_gen,w]

theorem nested_tracks (b : Tracks e G E) (d : Tracks (f.trans e) G G₀) :
    Tracks f E G₀ := by
  intro z
  apply push_injective e
  rw [← b,nested,d,nested]

end

end NR53.Wedge.Spin.Deferred.Ledger
