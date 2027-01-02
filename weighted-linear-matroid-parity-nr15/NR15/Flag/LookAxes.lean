import NR15.Flag.LookMarkCount
import NR15.Marks.Moved
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lookahead

open NR53 NR53.Branched NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested
open NR53.Repair.Actual.Middle.Veil
open NR15.Flag NR15.Flag.Tail NR15.Marks NR15.Root.Solo.Relaunch
open Finset
open scoped symmDiff Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {p n r : ℕ} {S S₀ : Selection r} {u : S ⊆ S₀}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {a : Layout p S n} {c : Upper (Fin n)}
  {θ φ : Fin n → Fin n} {Δ : Set (Fin n)} {L : List (Fin n)}
  {J K H Z X Y : Selection p} {x y z w g h d : Mem Bool} {v : Addr}

open NR53.Wedge.Spin.Crop NR15.Flag.Macro.Migrate
variable {e : Fin n ≃ Fin n} {ξ : Upper (Fin n)}


variable {B U T : ℕ} {E : Selection p} {c' : Upper (Fin n)}

/-- The changed pairs are all on the exposed side of the current cut. -/
def Visible (a : Layout p S n) (c : Upper (Fin n)) (X J : Selection p) :=
  axes a X J ⊆ Pinnacle.outside c

theorem Visible.initial (a : Layout p S n) (c : Upper (Fin n)) (X : Selection p) :
    Visible a c X X := by
  rintro i ⟨j,q,_⟩
  simp at q

theorem Visible.restrict (h : Visible a c X J) {S' : Selection r} (u : S' ⊆ S) :
    Visible (a.restrict u) c X J := h

theorem Visible.moved (h : Visible (layout t₀) c X J) (fr : UpperFrame e.toEmbedding c ξ) :
    Visible (layout (shift e t₀)) ξ X J := by
  unfold Visible
  rw [axes_shift]
  intro i y
  have q := h y
  exact ⟨fr.full.mem.mpr q.1,mt fr.hidden.mp q.2⟩

theorem Visible.extend (h₀ : Visible a c X J)
    (u : Pinnacle.outside c ⊆ Pinnacle.outside c')
    (v : axes a J Y ⊆ c.hidden ∩ Pinnacle.outside c') :
    Stable X J Y ∧ Visible a c' X Y := by
  have m : Stable X J Y := by
    unfold Stable
    rw [change_eq,change_eq]
    apply disjoint_left.mpr
    intro i x y
    exact (h₀ (show a.leg (i,false) ∈ axes a X J from ⟨i,x,false,rfl⟩)).2
      (v (show a.leg (i,false) ∈ axes a J Y from ⟨i,y,false,rfl⟩)).1
  refine ⟨m,?_⟩
  rintro i ⟨j,z,t,rfl⟩
  rw [←change_eq,m.split,change_eq,change_eq,mem_union] at z
  rcases z with z|z
  · exact u (h₀ ⟨j,z,t,rfl⟩)
  exact (v ⟨j,z,t,rfl⟩).2

theorem Visible.open_more (h₀ : Visible a c X J)
    (u : Pinnacle.outside c ⊆ Pinnacle.outside c')
    (s : Space a c') (q : c'.Separate) (l : c'.Changed θ φ L)
    (m : ∀ i ∈ L, i ∈ c'.zone) (v : ∀ i ∈ L, i ∈ c.hidden)
    (eq : Y = J ∆ project a c' L) :
    Stable X J Y ∧ Visible a c' X Y := by
  apply h₀.extend u
  rintro i ⟨j,t,r,rfl⟩
  rw [←change_eq,undo eq] at t
  obtain ⟨w,y⟩ := (s.visible q l m j r).mp t
  exact ⟨v _ w,m _ w,y⟩

theorem Visible.notified (h₀ : Visible a c X J) (e₀ : E ⊆ changed X J) :
    Visible a c Z (align K Z E) ∧ axes a Z (align K Z E) ⊆ axes a X J := by
  suffices axes a Z (align K Z E) ⊆ axes a X J from
    ⟨fun _ h => h₀ (this h),this⟩
  rintro i ⟨j,r,t,rfl⟩
  have b := e₀ (listed r)
  rw [change_eq] at b
  exact ⟨j,b,t,rfl⟩

theorem Visible.checked (h₀ : Visible (layout t₀) c X J)
    (e₀ : E ⊆ changed X J) (a₀ : oldMark p z = Z) (a₁ : oldMark p w = align K Z E) :
    Checked t₀ c z w (axes (layout t₀) Z (align K Z E)) ∧
    axes (layout t₀) Z (align K Z E) ⊆ axes (layout t₀) X J ∧
    Observe K (oldMark p z) (oldMark p w) := by
  have g := h₀.notified (K:=K) (Z:=Z) e₀
  refine ⟨?_,g.2,by rw [a₀,a₁];exact observe_align ..⟩
  intro i t b
  rw [a₀,a₁] at t
  have v : (layout t₀).leg (i,b) ∈ axes (layout t₀) Z (align K Z E) :=
    ⟨i,t,b,rfl⟩
  exact ⟨v,g.1 v⟩

theorem Visible.charged (h₀ : Visible (layout t₀) c X Y) (st : Stable X J Y)
    (a₀ : oldMark p z = Z) (a₁ : oldMark p w = align Y Z (select T X J Z)) :
    Checked t₀ c z w (axes (layout t₀) (oldMark p z) (oldMark p w)) ∧
    axes (layout t₀) (oldMark p z) (oldMark p w) ⊆ axes (layout t₀) X J ∧
    Observe Y (oldMark p z) (oldMark p w) := by
  obtain ⟨u,v,o⟩ := h₀.checked st.selected a₀ a₁
  refine ⟨by rwa [a₀,a₁],?_,o⟩
  rw [a₀,a₁]
  rintro i ⟨j,t,b,rfl⟩
  have q := select_sub (listed t)
  rw [change_eq] at q
  exact ⟨j,q,b,rfl⟩

end NR15.Flag.Lookahead
