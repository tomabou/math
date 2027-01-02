import NR53.TilePay
import NR53.PressRun

/-! The postorder archive after the exchange inherits its partition under the actual address substitution. The restart invariants imply the required normalization of the pivots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
variable {c : Mem F} {y : Package F} {M : Grid F}
open Postorder.Split Contacts.Remap
variable {S₀ : Table} {X : Shrink F} {U : Copy F} {ι : Type*} {σ δ : ℝ}

def Divided (x : Shrink F) (d : Table) :=
  Runs.Blocks x.count (fun i => (x.entries i).1) d

theorem Divided.reindex (u : Divided X S₀) :
    Runs.Blocks X.order.count X.order.pin S₀ := by
  refine Runs.Blocks.rename u X.pos ?_
  intro o b
  have t : X.order.flags o = X.note o :=
    tab_in (0,fun _ => 0,0,0,fun _ => false) X.note b
  rw [Contacts.Remap.Work.pin,t]
  rfl

theorem Supports.admissible (u : Supports A w L J S l τ (clean (package U)) α q P₀ A₀ H)
    (v : Divided U.1 S₀) : Runs.Valid U.1.order S₀ := by
  have sz : U.1.width = n := u.size
  subst n
  let x := U.1
  have t := u.order.kept.taped
  have r : x.count = α.nodes := u.count
  refine ⟨v.reindex,?_,?_,?_,u.small,?_,?_⟩
  · apply Postorder.sound (e:=Equiv.refl _) (L:=α.zone)
    have b := t.span
    rw [zero_add,← r] at b
    exact b
  · intro i b
    exact tab_in 0 id b
  · intro i b
    exact tab_in 0 id b
  · intro i b e
    change i < x.rows
    change tab false x.width (fun i => decide (i < x.rows)) i = true at e
    rw [tab_in _ _ (show i < x.width from b),decide_eq_true_eq] at e
    exact e
  intro o b
  obtain ⟨j,_,f,hj,_⟩ := t.colors (Nat.zero_le o) (by rw [zero_add,← r];exact b)
  change x.order.pin o = j.val at f
  change rectangle x.count x.width x.archive.2.2 o j.val = 1 at hj
  rw [rectangle_in _ (show o < x.count from b) j.isLt] at hj
  change x.archive.2.2 o (x.order.pin o) = 1
  rwa [f]

/-! Replace the contact arrays in a restart package. Only entries in the physical rectangle are observed by the support predicate. -/
def packRuns (u : Copy F) (s : Table) : Package F :=
  let x := u.1
  let r := Runs.build x.order s
  ((((x.rows,x.cropped),r),u.2.1.2.1),u.2)

def refolded (u : Copy F) (s : Table) := clean (packRuns u s)

theorem refolded_at (g : Runs.Valid U.1.order S₀) {i j : ℕ}
    (a : i < U.1.rows) (b : j < U.1.width) (o : ℕ) :
    (refolded U S₀).1.blocks o i j = (clean (package U)).1.blocks o i j := by
  let x := U.1
  let R := Runs.build x.order S₀
  let Y := x.order.result
  change store R x.count (cleanGrid x.rows x.width U.2.2 (R x.count)) o i j =
    store Y x.count (cleanGrid x.rows x.width U.2.2 (Y x.count)) o i j
  by_cases h : o = x.count
  · subst o
    rw [store_same,store_same,cleanGrid,cleanGrid,
      rectangle_in _ (show i < x.rows from a) (show j < x.width from b),rectangle_in _ a b]
    have m : R x.count i j = Y x.count i j := g.correct a b _
    rw [m]
  rw [store_other _ _ h,store_other _ _ h]
  exact g.correct a b _

def withBlocks (y : Package F) (R : Mem (Grid F)) : Package F :=
  (((y.1.1.1,R),y.1.2),y.2)

theorem Supports.patch (u : Supports A w L J S l τ y α q P₀ A₀ H)
    (R : Mem (Grid F)) (e : ∀ (i : Fin n), i.val < y.1.rows → ∀ (j : Fin n) o,
      R o i.val j.val = y.1.blocks o i.val j.val) :
    Supports A w L J S l τ (withBlocks y R) α q P₀ A₀ H := by
  have transfer (o : ℕ) (V : Set (Fin n)) (B : Form F (Fin n → F))
      (r : StoredAt n y.1.rows y.1.blocks o V B) : StoredAt n y.1.rows R o V B := by
    intro i a b j d
    rw [e i b j]
    exact r _ a b _ d
  refine ⟨⟨u.size,u.small,u.area,u.label,?_,u.pairs,u.even,u.count,
    transfer _ _ _ u.next,u.outside,u.legal,u.blank,u.silent,u.quiet,u.evenUnit,u.light⟩,
    u.listed,u.marks,u.mask,u.board,u.uniform,u.twin,u.basis,u.fees,u.signed⟩
  exact u.order.map (fun _ _ _ _ _ => transfer _ _ _)

theorem clean_with (y : Package F) (R : Mem (Grid F)) :
    clean (withBlocks y R) = withBlocks (clean y) (clean (withBlocks y R)).1.blocks := rfl

theorem refolded_eq (U : Copy F) (S₀ : Table) :
    refolded U S₀ = withBlocks (clean (package U)) (refolded U S₀).1.blocks :=
  clean_with (package U) (Runs.build U.1.order S₀)

theorem Supports.refold (u : Supports A w L J S l τ (clean (package U)) α q P₀ A₀ H)
    (v : Divided U.1 S₀) :
    Supports A w L J S l τ (refolded U S₀) α q P₀ A₀ H := by
  have sz : U.1.width = n := u.size
  have g := u.admissible v
  rw [refolded_eq]
  exact u.patch (refolded U S₀).1.blocks (fun _ b j o => refolded_at g b (j.isLt.trans_eq sz.symm) o)

theorem Rebuilt.refold (b : Rebuilt A w L J S l (clean (package U))) (v : Divided U.1 S₀) :
    Rebuilt A w L J S l (refolded U S₀) := by
  obtain ⟨m,τ,γ,q,P₂,A₂,M,r⟩ := b
  exact ⟨m,τ,γ,q,P₂,A₂,M,r.refold v⟩

end NR53.Branched.Restart
