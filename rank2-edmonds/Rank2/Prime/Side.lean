import Rank2.Prime.First

/-! Rigidity of affine labels from neighboring ratio equations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
variable {f g r u v w : Fin m → K} {Z : Cells m K}

open scoped Matrix

open scoped Classical

variable {B : Fin m → Prop} {L A D : Fin m → Fin m → K}

structure SideLabels (W : Cells m K) (B : Fin m → Prop) (L A D : Fin m → Fin m → K) :
    Prop where
  graph : Naji.Prime (Edge W)
  side : ∀ ⦃i j⦄, Edge W i j → (B i ↔ ¬B j)
  live : ∀ ⦃i j⦄, B i → Edge W i j → D i j ≠ 0
  flat : ∀ ⦃i j k⦄, B i → Far W i j → Far W i k → Edge W j k → L i j = L i k
  sync : ∀ ⦃i j k⦄, B i → Edge W i k → Edge W j k → i ≠ j →
    (A i k - L i j) / D i k = (A j k - L j i) / D j k

namespace SideLabels
variable (h : SideLabels W B L A D)
include h

theorem same (e : Edge W i k) (g : Edge W j k) : B i ↔ B j :=
  (h.side e).trans (h.side g).symm

theorem inside (hi : B i) (hj : B j) (hne : i ≠ j) : Far W i j :=
  ⟨hne,by by_contra e; exact (h.side e).mp hi hj⟩

theorem good : Fan.Good (Edge W) B (fun i j => if B j then L i j else 0) := by
  refine ⟨h.graph,h.side,?_,?_⟩
  · intro i j l k hi ni e g
    by_cases hj : B j
    · have hh : Far W i k := ⟨fun e' => (h.side e).mp hj (e' ▸ hi),not_not.mp ni⟩
      have hu := h.inside hi hj (fun eq => ni (eq ▸ e))
      have hl := (h.same g e).mpr hj
      have hv := h.inside hi hl (fun eq => ni (eq ▸ g))
      simp only [hj,hl,ite_true,h.flat hi hu hh e,h.flat hi hv hh g]
    · have hl : ¬B l := mt (h.same g e).mp hj
      simp [hj,hl]
  · intro i j l k hi u v t hij hil hjl h1 h2
    have hj := (h.same v u).mpr hi
    have hl := (h.same t u).mpr hi
    simp only [hi,hj,hl,ite_true] at h1 h2 ⊢
    have hu : (A i k-L i j)/D i k = (A i k-L i l)/D i k := by
      rw [h.sync hi u v hij,h.sync hi u t hil,h1,h2,h.sync hj v t hjl]
    have he := (div_left_inj' (h.live hi u)).mp hu
    linear_combination -he

theorem rigid (hi : B i) (hn : Far W i j) (hm : Far W i k) : L i j = L i k := by
  have hh : ∀ ⦃j⦄, Far W i j → ∃ p, B p ∧ i ≠ p ∧ L i j = L i p := by
    intro j hn
    by_cases hj : B j
    · exact ⟨j,hj,hn.1,rfl⟩
    obtain ⟨p,e⟩ := h.graph.has j
    have hp : B p := Classical.byContradiction (fun a => hj ((h.side e).mpr a))
    have ht := h.inside hi hp (fun eq => h.graph.symm e (eq ▸ hn.2))
    exact ⟨p,hp,ht.1,h.flat hi hn ht e⟩
  obtain ⟨p,hp,np,ep⟩ := hh hn
  obtain ⟨q,hq,nq,eq⟩ := hh hm
  rw [ep,eq]
  simpa [hp,hq] using h.good.rigid hi hp hq np nq

theorem offset (hi : B i) (e : Edge W i k) (g : Edge W j k) (hi' : Far W i l)
    {p} (hj' : Far W j p) :
    (A i k - L i l) / D i k = (A j k - L j p) / D j k := by
  have hj := (h.same g e).mpr hi
  by_cases he : i = j
  · subst j; rw [h.rigid hi hi' hj']
  rw [h.rigid hi hi' (h.inside hi hj he),h.rigid hj hj' (h.inside hj hi (Ne.symm he))]
  exact h.sync hi e g he

end SideLabels

end Rank2.Prime
