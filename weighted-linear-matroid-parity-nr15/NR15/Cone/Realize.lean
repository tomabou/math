import NR15.Cone.Firm

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cone

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR15.Cedar NR53.Branched.Restitch
variable {f g : Replace.Packet F} {Z : Set (Fin m)} {G : Set (Fin n)}
  {μ : Fin n → Prop} {φ : Fin m → Prop} {b₀ b₁ : ℕ} {θ : Bool}
  {R : Request F} {ν : Reprice.Task (Ordinary.Name p T) m}
variable {ν₀ : Reprice.Task (Ordinary.Name p S) m} {S₀ : Postorder.Split.Table}
set_option quotPrecheck false


variable [NeZero n]

theorem tighten (a : Kept (Refill.tag y n).Known θ o α π q s P₀ A₀)
    (d : (Refill.tag y n).Fresh o α.zone) (v : ∀ i ∈ α.zone, π i = y.table.2 i.val)
    (g : ∀ k < y.count, Narrow y n k) :
    Kept (Refill.tag y n).Known true o α π q s P₀ A₀ := by
  induction a with
  | void => exact .void
  | pair e t s => exact .pair e t s
  | merge a _ e i j =>
    exact .merge (i (d.sub Set.subset_union_left) (fun i y => v _ (.inl y)))
      (j (d.next e a.taped.span) (fun i y => v _ (.inr y))) e
  | @raise o a _ p _ _ _ l j x _ _ c h m f b r u t _ e z ih =>
    refine .raise (ih d v) h m f b r u t ?_ e z
    intro _ i nz
    have w : y.vectors (o+a.nodes) i.val = x i :=
      (rectangle_in y.vectors z.valid i.isLt).symm.trans (congrFun z.row i)
    have si : i ∈ a.zone := Classical.byContradiction (fun h => nz (t _ h))
    have k := g _ z.valid j z.pin i ((z.area _).mpr si) (w.symm ▸ nz)
    have h₀ := Old.previous c.taped d v
    rw [h₀ _ si,h₀ _ m,show (y.flags (o+a.nodes)).2.2.2.1 = l from z.time] at k
    exact k
  | adjust _ t h ih => exact .adjust (ih d (fun i e => (h _ e).1.trans (v _ e))) t h

theorem Exact.strong (a : Exact n x f)
    (e : Kept (orderTag n f).Known θ 0 α (leafFees n x) q s P₀ A₀) :
    Kept (orderTag n f).Known true 0 α (leafFees n x) q s P₀ A₀ :=
  tighten (y:=proxy x f) e (by intro i d;omega) (fun _ _ => rfl) (fun k d => (a.rules k d).2)


end NR15.Cone
