import NR53.DunlinLedgerChain
import NR53.WideLabLedgerCrop

/-! List all changes of virtual pins and sum the corresponding local contacts in the same order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew
open scoped Classical

section
variable {F V : Type} [Field F] [DecidableEq F]
  {n m t : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {g h : V} {l l' : List V} {B : Base V n} {D D' : V → Act F n}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L S : Set (Fin n)} {a b i j : Fin n} {p s : Fin n → ℤ}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {A Z : Form F (Fin n → F)} {G R : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {H : Form F (Fin m → F)} {Y : List (Fin m)}
  {x : Ext F (Fin n → F)} {X : List (Fin n)}

def turns (D D' : V → Act F n) : List V → List (Fin n)
  | [] => []
  | g::l => turns D D' l ++ Upper.turn (D g).pin (D' g).pin

def patches (e : Fin m ↪ Fin n) (B : Base V n) (H : Form F (Fin m → F)) :
    List V → Form F (Fin n → F)
  | [] => emptyForm F _
  | g::l => (localForm e (B.area g) H).plus (patches e B H l)

theorem in_turn (d : ∀ g, B.legal g (D g)) (d' : ∀ g, B.legal g (D' g))
    (r : i ∈ Upper.turn (D g).pin (D' g).pin) : i ∈ B.area g := by
  rcases (Upper.turn_mem _ _ _ |>.mp r).2 with rfl|rfl
  · exact (d g).held.current
  · exact (d' g).held.current

theorem occurs (r : i ∈ turns D D' l) :
    ∃ g ∈ l, i ∈ Upper.turn (D g).pin (D' g).pin := by
  induction l with
  | nil => simp [turns] at r
  | cons g l ih =>
    rw [turns,List.mem_append] at r
    rcases r with h|h
    · obtain ⟨k,m,e⟩ := ih h
      exact ⟨k,List.mem_cons_of_mem _ m,e⟩
    exact ⟨g,List.mem_cons_self ..,h⟩

end

/-! The list of all moved axes contains no repetitions and is exactly the restriction of the selected word to hidden leaves. -/
section
variable {F V : Type} [Fintype V] [Field F] [DecidableEq F]
  {n m t : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {g h : V} {l l' : List V} {B : Base V n} {D D' : V → Act F n}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L S : Set (Fin n)} {a b i j : Fin n} {p s : Fin n → ℤ}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {A Z : Form F (Fin n → F)} {G R : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {H : Form F (Fin m → F)} {Y : List (Fin m)}
  {x : Ext F (Fin n → F)} {X : List (Fin n)}

theorem turn_nodup (i j : Fin n) : (Upper.turn i j).Nodup := by
  by_cases h : i = j
  · simp [Upper.turn,h]
  · simp [Upper.turn,h,Ne.symm h]

theorem turns_nodup (d : ∀ g, B.legal g (D g)) (d' : ∀ g, B.legal g (D' g))
    (h : l.Nodup) : (turns D D' l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons g l ih =>
    obtain ⟨v,n⟩ := List.nodup_cons.mp h
    rw [turns]
    refine List.nodup_append.mpr ⟨ih n,turn_nodup _ _,?_⟩
    intro i r j q a
    subst j
    obtain ⟨k,z,p⟩ := occurs r
    exact v ((B.eq (in_turn d d' p) (in_turn d d' q)) ▸ z)

theorem turn_entry (h : g ∈ l) (r : i ∈ Upper.turn (D g).pin (D' g).pin) :
    i ∈ turns D D' l := by
  induction l with
  | nil => cases h
  | cons k l ih =>
    rw [turns,List.mem_append]
    rcases List.mem_cons.mp h with rfl|q
    · exact .inr r
    exact .inl (ih q)

end

end NR53.Wedge.Spin.Deferred.Ledger
