import NR15.Tier.BuStorm
import NR15.Ages.Opened
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Marks

open NR53 NR53.Branched NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested
open NR53.Repair.Actual.Middle.Veil
open NR15.Flag NR15.Flag.Tail NR15.Root.Solo.Relaunch
open Finset
open scoped symmDiff Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {p n r : ℕ} {S S₀ : Selection r} {u : S ⊆ S₀}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {a : Layout p S n} {c : Upper (Fin n)}
  {θ φ : Fin n → Fin n} {Δ : Set (Fin n)} {L : List (Fin n)}
  {J K H Z X Y : Selection p} {x y z w g h d : Mem Bool} {v : Addr}

def axes (a : Layout p S n) (Z W : Selection p) : Set (Fin n) :=
  {i | ∃ j ∈ Z ∆ W, ∃ b, a.leg (j,b) = i}

theorem listed {j : Fin p} (e : j ∈ Z ∆ align K Z H) : j ∈ H := by
  simp only [mem_symmDiff,align,mem_union,mem_inter,mem_sdiff] at e
  tauto

theorem change_eq : changed J K = J ∆ K := by
  ext; simp only [Tail.changed,mem_union,mem_symmDiff,mem_sdiff]

theorem undo (e : K = J ∆ X) : changed J K = X := by
  rw [e,change_eq]
  ext; simp only [mem_symmDiff];tauto

theorem affected (s : Space a c) (q : c.Separate)
    (l : c.Changed θ φ L) (m : ∀ i ∈ L, i ∈ c.zone)
    (u₀ : ∀ i, i ∈ L ↔ i ∈ Δ) (e : H ⊆ project a c L) :
    axes a Z (align K Z H) ⊆ Δ ∩ Pinnacle.outside c := by
  rintro _ ⟨j,f,b,rfl⟩
  obtain ⟨y,w⟩ := (s.visible q l m j b).mp (e (listed f))
  exact ⟨(u₀ _).mp y,m _ y,w⟩

theorem checked (s : Space ((layout t₀).restrict u) c) (q : c.Separate)
    (l : c.Changed θ φ L) (m : ∀ i ∈ L, i ∈ c.zone)
    (u₀ : ∀ i, i ∈ L ↔ i ∈ Δ) (e : H ⊆ project ((layout t₀).restrict u) c L)
    (a₀ : oldMark p z = Z) (a₁ : oldMark p w = align K Z H) :
    Checked t₀ c z w (axes (layout t₀) Z (align K Z H)) ∧
    axes (layout t₀) Z (align K Z H) ⊆ Δ ∧
    Observe K (oldMark p z) (oldMark p w) := by
  have g : axes (layout t₀) Z (align K Z H) ⊆ Δ ∩ Pinnacle.outside c :=
    affected (a:=(layout t₀).restrict u) (Z:=Z) (K:=K) s q l m u₀ e
  refine ⟨?_,fun i h => (g h).1,by rw [a₀,a₁];exact observe_align ..⟩
  intro i y b
  rw [a₀,a₁] at y
  have a₂ : (layout t₀).leg (i,b) ∈ axes (layout t₀) Z (align K Z H) :=
    ⟨i,y,b,rfl⟩
  exact ⟨a₂,(g a₂).2⟩


end NR15.Marks
