import NR15.Pine.Tile
import NR15.Pine.Equal
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pine


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Front NR15.Cedar
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l r d p : ℕ} [NeZero n]
  {x y : Tableau F} {i j : Fin n} {κ κ' : Replace.Packet F}
  {θ : Bool} {α β : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {μ : Fin n → Prop}


open NR15.Canopy NR53.Phys NR53.Phys.Roll NR53.Phys.Reader.Collect
variable {t u v b m : ℕ} {f g : Replace.Packet F} {a₀ : Entry F}
  {xs : List (Entry F)} {X Y : Refill.File F} {U : Set (Fin n)}
variable {a a' : Fin n → Fin n} {h h' : Fin n → Pile F}

open NR53.Wedge.Spin.Fold NR53.Branched.Reduce

theorem proper (b : Condition n (proxy x f) μ) : Proper n x f μ := by
  have c (k : ℕ) (d : k ∈ plain n f μ) : Calm μ (Old.area n f k) :=
    fun i m z => d.2 ⟨i,m,z⟩
  refine ⟨fun _ m => m.1,?_,fun k d => b.rule k d.1 (c _ d)⟩
  intro k d l e i j g
  exact ⟨e.trans d.1,fun ⟨o,p,t⟩ => c k d o (b.form.nested e.le d.1 g j p) t⟩

theorem settled {ys : List (Slip F (Fin n))} (s : FullRecord n f a h)
    (y : Archive n X.tape a h) (w : Separate n X.tape μ)
    (b : Stack n f ys) (u : Mast.Plain ys) (x : Tableau F)
    (r : Sorted n (removed n x f).2) (e : Legal n (removed n x f).2)
    (v : Condition n X μ) (p : ∀ i : Fin n, X.table.2 i.val = (removed n x f).1.2 i.val) :
    Proper n (removed n x f).1 (removed n x f).2 μ := by
  have d := (fromSorted (Z:=Set.univ) (e.valid r)).1
  exact proper (v.adopt (archived s y w b u x d) r e (fun _ _ _ _ => p _))


end NR15.Pine
