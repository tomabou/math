import NR15.Root.VaultSeed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Vault
open NR53 NR15.Run Finset NR15.Root.Port
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.RangeCheck NR53.Skew Matrix Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {M K B : Matrix I I F} {S T U Q R X W : Finset I}
    {e : I → ℕ} {χ : I → Bool} {i j k : I} {o : ℕ} {D D₀ D₁ : Factors F}
    {n m q r a b : ℕ} {A L C : Grid F} {s t : Stack} {ids js : Mem ℕ}
    {δ η ε : ℝ}
open DNS.Spine Fieldwork
variable {h : I → I} {f g : Mem ℕ} {c : Mem Bool} {v : Seed F} {j₀ : ℕ}

def Clear (A : Grid F) (T : Finset ℕ) : Prop :=
  ∀ i j, (i ∉ T ∨ j ∉ T) → A i j = 0

theorem place_clear (p : Clear A (S.image e)) (u : Stack.Lists s (U.image e))
    (v : Stack.Lists t (T.image e)) (m : U ⊆ S) (w : T ⊆ S) :
    Clear (place s t A L) (S.image e) := by
  intro i j h
  by_cases x : i ∈ U.image e
  · have y : j ∉ T.image e := fun r => h.elim
      (fun z => z (image_mono e m x)) (fun z => z (image_mono e w r))
    obtain ⟨a,d,rfl⟩ := u.exists x
    rw [place,scatter_on u d,scatter_off v y]
  rw [place_off u x,p i j h]

theorem unfold_clear (u : Stack.Lists s (U.image e)) (v : Stack.Lists t (T.image e))
    (m : U ⊆ T) : Clear (unfoldRows s t A) (T.image e) :=
  place_clear (place_clear (fun _ _ _ => rfl) v u (Subset.refl _) m) u v m (Subset.refl _)

theorem release_clear (u : Pointed e U s) (v : Pointed e T t) (m : U ⊆ T) :
    Clear (release D s t) (T.image e) := unfold_clear u.2 v.2 m

def mirror (n i : ℕ) := if i < n then n+i else i-n

def patch (n : ℕ) (A : Grid F) : Grid F :=
  tab (fun _ => 0) (2*n+1) fun i => store (A i) (mirror n i) (if i < n then -1 else 1)

theorem patch_at (u : a < 2*n+1) :
    patch n A a b =
      if b = mirror n a then (if a < n then -1 else 1) else A a b := by
  rw [patch,tab_in _ _ u]
  by_cases t : b = mirror n a
  · rw [t,store_same,ite_eq_left rfl]
  rw [ite_eq_right t,store_other _ _ t]

theorem quick_patch : Quick F (fun p : ℕ × Grid F => 2*p.1+1)
    (fun p => patch p.1 p.2) :=
  Index.tabQuick (by circuit) (by circuit)
    (show Fixed F (fun v : (ℕ × Grid F) × ℕ => store (v.1.2 v.2) (mirror v.1.1 v.2)
      (if v.2 < v.1.1 then -1 else 1)) by circuit)

def stamp (F : Type) [Field F] [DecidableEq F] : Job F (ℕ × Grid F) (Port.Factors F) :=
  (Job.fast _ _ quick_patch).seq (Job.step nil (by circuit))

end NR15.Root.Vault
