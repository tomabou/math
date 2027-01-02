import NR15.Root.HiLoaded
import NR53.PostData

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Tuning
open NR53.Wedge NR53.Wedge.Spin NR53.Skew
variable {F I : Type} [Field F] [DecidableEq I]
  {p q s t r f π : I → ℤ} {w b a : ℤ} {x y z g : Ext F (I → F)}
  {B D E G : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {A H : Form F (I → F)} {X Y Z W : List I}
  {P Q : FamilyOut F I} {α : Spin.Structure I} {k : Bool} {i j : I}
variable [Fintype I]
  {M N : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {u v d : ℤ} {P' : FamilyOut F I}

variable {δ : Gap I}

variable [DecidableEq F] {σ : Session F I} {Δ : Set I} {K : Matrix I I F}

open NR53.Replace.Adaptive

set_option maxHeartbeats 1200000 in
theorem refit (g₀ : Bounded δ p A) (g₁ : Located δ α) (t : Sides s) (a₀ : Taped (ReadyAt σ Δ) k 0 α π p s P D) (o : ∀ i, s i % 2 = 1)
    (a : α.uniform s) (leg : Legal p s A)
    (m : α.Closed Z) (n : Z.Nodup) (v : ∀ i ∈ Z, i ∈ α.zone)
    (b : W.Nodup) (g : ∀ i ∈ W, i ∉ α.zone) (k : weight π Z + weight p W = 0)
    (sel : Exactly Δ α.zone Z) (init : σ.Start Δ 0 α.zone π)
    (d : Regular (corner (physical (forestForm A D)) (Z++W))) :
    ∃ Dᵦ, Principal (Z++W) (physical (forestForm A D)) Dᵦ ∧ Loaded δ σ α π p s Dᵦ Z W := by
  have c := a₀.built
  obtain ⟨X,h,u⟩ := c.ordered m n v
  have l := regular_reorder (K:=forestForm A D) d (append_outside v n b g)
    (u.symm.append_right W)
  have e := assembled_regular c (c.distinct h) b g h.belongs l
  obtain ⟨_,f⟩ := (c.reads _ _ _).mpr ⟨X,h,reorder_cost u π,rfl,rfl⟩
  obtain ⟨Y,q,P₁,A₁,H,w,tape,_,_⟩ := a₀.exchange o leg b g f k e
    ⟨X,c.distinct h,(fun i => u.mem_iff.trans (sel i)),rfl⟩ init
  obtain ⟨_,_,_,z,_⟩ := w.shifted
  have y : Y.Perm Z := (z.selected (c.distinct h) rfl).trans u
  have r₀ := w.pivoted.reorder ((forestForm A D).table_alt _) w.nodup w.regular
    (y.append_right W)
  exact ⟨_,r₀.2,load g₀ g₁ leg t c w b g k a tape y⟩



open NR53.Postorder
variable {job : Postorder.Job F} {e : I ≃ Fin job.width}

theorem proceed (v : Postorder.Prepared job e k α π p s P D A Z W)
    (g₀ : Bounded δ p A) (g₁ : Located δ α) (t : Sides s)
    (m : Principal (Z++W).reverse (physical (forestForm A D)) K) :
    Loaded δ (job.session e) α π p s K Z W := by
  obtain ⟨U,h,u⟩ := refit g₀ g₁ t v.known v.odd v.same v.legal v.closed v.unique v.leaves
    v.units v.outside v.tight (fun i => ⟨fun h => ⟨v.leaves i h,h⟩,fun h => h.2⟩)
    (v.readable.initial _) v.reg
  have eq := (h.reorder (Form.table_alt _ _) (append_outside v.leaves v.unique
    v.units v.outside) v.reg (List.reverse_perm _).symm).2.unique m
  rwa [← eq]

end Tuning
end NR15.Root.High
