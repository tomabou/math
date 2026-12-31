import NR53.TieLabPageFamily

/-! The input to a chain is the direct sum of its repaired children. Contacts between distinct old children have not yet been installed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K C D G J R : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
open Wedge.Spin Phys.Reader
variable {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {r : Bool} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Branched Branched.Refill
variable {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {a : ℕ} {labels : Mem ℕ} {fees : Mem ℤ} {bks : Mem (Grid F)}
  {y : Refill.File F} {γ : Spin.Structure (Fin n)}
  {g : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
variable {Y : Type} {q : Fin n → Y} {L : ℕ} {c : Mem F}

def onChildren (q : Fin n → Y) (C : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if q i = q j then C i j else 0

theorem onChildren_same {i j : Fin n} (h : q i = q j) : onChildren q C i j = C i j :=
  ite_eq_left h

theorem onChildren_diff {i j : Fin n} (h : q i ≠ q j) : onChildren q C i j = 0 :=
  ite_eq_right h

theorem onChildren_alt (q : Fin n → Y) (h : Alt C) : Alt (onChildren q C) := by
  apply Wedge.alt_of_entries (fun i => (onChildren_same rfl).trans (h.diagonal i))
  intro i j
  by_cases e : q i = q j
  · rw [onChildren_same e,onChildren_same e.symm,h.entry]
  rw [onChildren_diff e,onChildren_diff (Ne.symm e),neg_zero]

def links (q : Fin n → Y) (s : Fin n) (d : Fin n → ℤ)
    (K D : Matrix (Fin n) (Fin n) F) (f : V → Fin n → F) :=
  transport D (adjusted s d K f) - onChildren q (transport D K)

theorem links_alt (D : Matrix (Fin n) (Fin n) F) (h : Formation q s P d times color f K) :
    Alt (links q s d K D f) := by
  intro x
  rw [links,Matrix.sub_mulVec,dotProduct_sub,transport_alt D h.joined.active x,
    onChildren_alt q (transport_alt D h.alt) x,sub_self]

theorem link_shade {i j : Fin n} (h : Formation q s P d times color f K)
    (w : Preserves D color (rowBits n a)) (m : links q s d K D f i j ≠ 0) :
    tones n a i + tones n a j = 0 := by
  have e : rowBits n a j = !(rowBits n a i) := by
    by_cases v : transport D (adjusted s d K f) i j = 0
    · have k : transport D K i j ≠ 0 := by
        intro g
        apply m
        rw [links,Matrix.sub_apply,v,onChildren,Matrix.of_apply,g,ite_self,sub_zero]
      exact w.cross h.bipartite _ _ k
    exact w.cross h.joined.cross _ _ v
  cases u : rowBits n a i <;> cases v : rowBits n a j <;>
    simp [tones,Branched.signs,u,v] at e ⊢

theorem link_price {i j : Fin n} (h : Formation q s P d times color f K) (v : Internal q D)
    (u : Carries P p D) (m : links q s d K D f i j ≠ 0) : 0 ≤ p i + p j := by
  rw [links,Matrix.sub_apply] at m
  by_cases e : q i = q j
  · rw [onChildren_same e] at m
    apply h.joined.corrected (fun i j z => h.together _ _ (v i j z)) u i j (h.together _ _ e)
    rw [Matrix.sub_apply]
    exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp m))
  rw [onChildren_diff e,sub_zero] at m
  exact (abs_nonneg _).trans (h.carried v u e m)

theorem link_legal (h : Formation q s P d times color f K)
    (v : Internal q D) (u : Carries P p D) (w : Preserves D color (rowBits n a)) :
    Legal p (tones n a) (matrixForm (links_alt D h)) := by
  intro i j r
  rw [matrix_at] at r
  exact ⟨link_price h v u r,link_shade h w r⟩

/-! Inserting all cross contacts and the negative rank-two correction preserves the stored coefficients and the raw matrix interpretation. -/
section

structure ChildrenAt (τ : Reprice.Task X n) (q : Fin n → Y) (a : ℕ)
    (κ : Replace.Packet F) (β : Spin.Structure (Fin n)) (K D : Matrix (Fin n) (Fin n) F)
    (M W : (Fin n → F) →ₗ[F] (Fin n → F)) (π p P : Fin n → ℤ) (color : Fin n → Bool) : Prop where
  rows : a ≤ n
  toll : Tolls τ π
  signs : Twins (Recording.label τ) (tones n a)
  sub : ∀ i j, β.together i j → q i = q j
  split : Internal q D
  unit : IsUnit D
  price : Carries P p D
  sides : Preserves D color (rowBits n a)
  link : Pulls D M W
  book : ∃ J, Footprint false κ β (Recording.label τ) π p (tones n a)
    J (onChildren q (transport D K)) M

namespace ChildrenAt
variable (e : ChildrenAt τ q a κ β K D M W π p P color)
  (h : Formation q s P d times color f K)
include e h

theorem source : Above p (D *ᵥ center s f) (P s) := by
  intro i t
  have a := h.start e.split e.price i t
  have b := h.nonneg i
  omega

theorem mono : MonoRow (rowBits n a) (color s) (D *ᵥ center s f) :=
  e.sides.mono (fun _ t => (h.rows.column t).1)

theorem corrected : Footprint false κ β (Recording.label τ) π p (tones n a)
    (Uncut.change (adjusted s d K f) W) (transport D (adjusted s d K f)) M := by
  obtain ⟨J,b⟩ := e.book
  have v := b.correct (Refill.odd _ _) e.signs (links_alt D h)
    (link_legal h e.split e.price e.sides)
  have eq : onChildren q (transport D K) + links q s d K D f =
      transport D (adjusted s d K f) := by
    rw [links,add_comm,sub_add_cancel]
  rw [eq] at v
  have t := v.chart.trans (e.link.change (adjusted s d K f))
  rwa [t] at v

end ChildrenAt

end

/-! Initial conditions of a real local invocation. The same state is used for the mathematical walk, the handoff to the next chain and the time account. -/
section

structure Begun (τ : Reprice.Task X n) (s : Fin n) (P d : Fin n → ℤ)
    (K : Matrix (Fin n) (Fin n) F) (f : V → Fin n → F) (color : Fin n → Bool)
    (z : Cabinet F) (W : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  depth : ∀ i : Fin n, TrueDepth (piles n z i)
  toll : Tolls τ (leafPrice n z)
  signs : Twins (Recording.label τ) (Front.paint n z.1.1)
  ready : ∃ (U H : Type) (_ : Fintype U) (_ : Fintype H)
      (B : Family F (Fin n) U) (A : Hubs B H) (P₀ : H → FamilyOut F (Fin n)), ∃ D M,
    Launch s P d K f D A z P₀ ∧
    Uncut (Uncut.change (adjusted s d K f) W) (Recording.label τ) (piles n z) (Wedge.home A) B.B
      (transport D (adjusted s d K f)) M ∧
    Pulls D M W ∧ Preserves D color (shade n z)

theorem Begun.completed (b : Begun τ s P d K f color z W) (h : Joined s P d times color f K) :
    Restored τ s P d K f color z (Uncut.thin (conclude z)) W := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a,w,l,e⟩ := b.ready
  exact outlet (Front.walk a.ready) a h w l e b.depth b.toll b.signs

theorem local_shade (y : Refill.File F) (c : Mem F) (α : ℤ) (L n : ℕ) :
    shade n (localInput y c α L) = rowBits n y.rows :=
  Restart.side_eq _ _

theorem local_paint (y : Refill.File F) (c : Mem F) (α : ℤ) (L n : ℕ) :
    Front.paint n (localInput y c α L).1.1 = tones n y.rows := by
  change Branched.signs (shade n (localInput y c α L)) = _
  rw [local_shade];rfl

namespace PageProof
variable (v : PageProof y τ r β T A₀ H₀ J C π p g G₀)
include v

theorem piles_eq (c : Mem F) (α : ℤ) (L : ℕ) :
    piles n (localInput y c α L) = y.pile n y.count := funext v.tower

theorem price_eq (c : Mem F) (α : ℤ) (L : ℕ) :
    evalAt n (localInput y c α L).1.1.1.2 = p := funext v.fee

theorem pin_eq (c : Mem F) (α : ℤ) (L : ℕ) :
    currentPin n (localInput y c α L) = g := by
  funext i
  change (if e : y.heads i.val < n then (⟨y.heads i.val,e⟩ : Fin n) else i) = _
  simp [v.head]

theorem leaf_eq (c : Mem F) (α : ℤ) (L : ℕ) :
    leafPrice n (localInput y c α L) = π := by
  rw [leafPrice,v.piles_eq,v.pin_eq,v.price_eq]
  exact funext (fun i => (v.past i).2.symm)

end PageProof

end

/-! Existence of a local search initialization and the resulting chain. No output predicate is assumed for the run. -/
namespace ChildrenAt
variable (e : ChildrenAt τ q a κ β K D M W π p P color)
  (h : Formation q s P d times color f K)

include e h

set_option maxHeartbeats 1000000 in
theorem activate
    (v : PageProof y τ false β T A₀ H₀ (Uncut.change (adjusted s d K f) W)
      (transport D (adjusted s d K f)) π p g G₀) (m : mat A₀ = M)
    (rows : y.rows = a)
    (src : ∀ i : Fin n, c i.val = (D *ᵥ center s f) i)
    (lim : ∀ i, d i ≤ (L:ℤ)) :
    Begun τ s P d K f color (localInput y c (P s) L) W := by
  have mon : MonoRow (rowBits n y.rows) (color s) (D *ᵥ center s f) := by
    rw [rows];exact e.mono h
  refine ⟨?_,?_,?_,Restart.Tips g,Restart.Main g,inferInstance,inferInstance,_,
    v.hubs (D *ᵥ center s f),Restart.outputs g G₀,D,mat A₀,?_,?_,?_,?_⟩
  · rw [v.piles_eq];exact fun i => (v.past i).1
  · rw [v.leaf_eq];exact e.toll
  · rw [local_paint,rows];exact e.signs
  · refine ⟨v.stacked src ⟨_,mon⟩ (e.source h),fun i j t => h.together _ _ (e.split i j t),
      ?_,e.unit,?_,?_,rfl,rfl,lim⟩
    · rw [v.price_eq];exact e.price
    · intro i j t
      exact h.together _ _ (e.sub i j ((v.same i j).mp (congrArg Subtype.val t)))
    intro i j t
    exact (v.uncut.exterior (fun a => t (Subtype.ext a))).symm
  · rw [v.piles_eq];exact v.uncut
  · rw [m];exact e.link
  rw [local_shade,rows];exact e.sides

end ChildrenAt

/-! The physical matrices inside the reference proof are erased before execution. Every header, pile clock and offset is retained. -/
section
open Front.Look Branched.Restitch
variable {base : Mem ℕ}

def emptyPage (n a : ℕ) (labels : Mem ℕ) (fees : Mem ℤ) (κ : Replace.Packet F) :=
  page n a labels fees κ (fun _ _ _ => 0)

def skim (u : Refill.Cell F) : Refill.Cell F :=
  (u.1,u.2.1,Uncut.thinPile u.2.2)

theorem skim_write (n a : ℕ) (labels : Mem ℕ) (fees : Mem ℤ) (κ : Replace.Packet F)
    (bks : Mem (Grid F)) (i o : ℕ) (u : Refill.Cell F) :
    skim ((page n a labels fees κ bks).write i o u) =
      (emptyPage n a labels fees κ).write i o (skim u) := by
  let y := page n a labels fees κ bks
  let w := emptyPage n a labels fees κ
  have d : w.flags = y.flags := rfl
  have e : w.data o = Uncut.thinData (y.data o) := rfl
  change skim (y.write i o u) = w.write i o (skim u)
  simp only [Refill.File.write,d,e]
  split
  · simp only [skim,Uncut.thin_add]
    rfl
  rfl

theorem skim_cell (n a : ℕ) (labels : Mem ℕ) (fees : Mem ℤ) (κ : Replace.Packet F)
    (bks : Mem (Grid F)) (i o : ℕ) :
    skim ((page n a labels fees κ bks).cell i o) =
      (emptyPage n a labels fees κ).cell i o := by
  induction o with
  | zero => rfl
  | succ o ih =>
    let y := page n a labels fees κ bks
    let w := emptyPage n a labels fees κ
    change skim (y.write i o (y.cell i o)) = w.write i o (w.cell i o)
    rw [skim_write,ih]

theorem skim_line (n a : ℕ) (labels : Mem ℕ) (fees : Mem ℤ) (κ : Replace.Packet F)
    (bks : Mem (Grid F)) (i : ℕ) :
    skim ((page n a labels fees κ bks).line i) =
      (emptyPage n a labels fees κ).line i := by
  by_cases h : i < n
  · rw [Refill.File.line,Refill.File.line,
      show (page n a labels fees κ bks).width = n from rfl,
      show (emptyPage n a labels fees κ).width = n from rfl,tab_in _ _ h,tab_in _ _ h]
    exact skim_cell _ _ _ _ _ _ _ _
  rw [Refill.File.line,Refill.File.line,
      show (page n a labels fees κ bks).width = n from rfl,
      show (emptyPage n a labels fees κ).width = n from rfl,tab_out _ _ (le_of_not_gt h),tab_out _ _ (le_of_not_gt h)]
  rfl

theorem skim_input (n a : ℕ) (labels : Mem ℕ) (fees : Mem ℤ) (κ : Replace.Packet F)
    (bks : Mem (Grid F)) (c : Mem F) (α : ℤ) (L : ℕ) :
    Uncut.thin (localInput (page n a labels fees κ bks) c α L) =
      localInput (emptyPage n a labels fees κ) c α L := by
  let y := page n a labels fees κ bks
  let w := emptyPage n a labels fees κ
  have g : y.heads = w.heads := by
    apply congrArg (tab 0 n)
    funext i
    have s := congrArg Prod.fst (skim_line n a labels fees κ bks i)
    exact s
  have e : y.fees = w.fees := by
    apply congrArg (tab (0:ℤ) n)
    exact funext (fun i => congrArg (fun u => u.2.1) (skim_line n a labels fees κ bks i))
  have u : (fun i => Uncut.thinPile (y.towers i)) = w.towers := by
    funext i
    by_cases h : i < n
    · rw [Refill.File.towers,Refill.File.towers,
      show y.width = n from rfl,show w.width = n from rfl,tab_in _ _ h,tab_in _ _ h]
      exact congrArg (fun u => u.2.2) (skim_line n a labels fees κ bks i)
    rw [Refill.File.towers,Refill.File.towers,
      show y.width = n from rfl,show w.width = n from rfl,
      tab_out _ _ (le_of_not_gt h),tab_out _ _ (le_of_not_gt h)]
    rfl
  change ((((((n,a),y.heads,(fun _ _ => 0),c),y.fees),-α,L,fun _ => 0),0,fun _ _ => 0),
    fun i => Uncut.thinPile (y.towers i)) = _
  rw [g,e,u]
  rfl

end

end NR53.Repair.Actual
