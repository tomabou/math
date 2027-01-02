import NR15.Capture.Row

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Capture


open NR53 Matrix Finset Module Skew NR53.Branched
open NR53.Wedge NR53.Wedge.Spin
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p n m : ℕ}
  {A : Mat F r p} {J V K : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {D : Chart.Marks F}
  {u v : Ext F (Fin n → F) →ₗ[F] F}
  {x y : Ext F (Fin n → F)} {B : Wedge.Form F (Fin n → F)}
  {z w : Fin n → F} {i j : Fin n} {L : Set (Fin n)}
local notation "Vec" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


theorem mono {M : Set (Fin n)} (e : OnAxes L x) (s : L ⊆ M) : OnAxes M x := by
  induction e with
  | unit => exact .unit
  | zero => exact .zero
  | add _ _ h g => exact .add h g
  | scale b _ h => exact .scale b h
  | left e _ h => exact .left (s e) h

theorem toggle_closed (h : OnAxes L x) {Y : List (Fin n)} (e : ∀ i ∈ Y, i ∈ L) :
    OnAxes L ((toggle F Y).symm x) := by
  induction Y generalizing x with
  | nil => exact h
  | cons i Y ih =>
    apply ih _ (fun j p => e _ (List.mem_cons_of_mem _ p))
    exact (OnAxes.left (e i List.mem_cons_self) h).add (h.remove (coord F i))

theorem reduced (e : T ⊆ S) : axes (a.restrict e) ⊆ axes a := by
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact left_mem a i
  · exact right_mem a ⟨i.val,e i.property⟩

theorem included (a : Layout p S n) (V : Selection p) (T : Selection r) :
    ∀ i ∈ a.used V T, i ∈ axes a := by
  intro i h
  rw [Layout.used,List.mem_append,a.real,a.single] at h
  rcases h with ⟨i,_,b,rfl⟩|⟨j,_,rfl⟩
  · exact left_mem a _
  · exact right_mem a _

theorem missing (e : T ⊆ S) (j : ↥S) (g : j.val ∉ T) :
    a.unit j ∉ axes (a.restrict e) := by
  rintro (⟨k,l⟩|⟨k,l⟩)
  · exact a.apart k j l
  · have u := a.inj (show a.unit ⟨k.val,e k.property⟩ = a.unit j from l)
    exact g (u ▸ (show (⟨k.val,e k.property⟩ : ↥S).val ∈ T from k.property))

end NR15.Capture
