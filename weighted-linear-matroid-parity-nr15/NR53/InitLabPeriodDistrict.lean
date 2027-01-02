import NR53.InitLabPeriodPayStep
import NR53.PaidLoop
import NR53.InitLabPeriodTaggedTree
import NR53.PreimageNames
import NR53.InitLabPeriodArea

/-! A bounded level traversal charges the same width and total number of rows at every level. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge

section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  open Matrix Bands
open scoped Classical
open Recovery Recovery.Labels Substitute Substitute.Pool
namespace WalkData
variable {z : WalkData F} {c : Recovery.Book F} {D : ℕ}

theorem iteration (z : WalkData F) (c : Recovery.Book F) (D : ℕ) :
    (step^[D] (z,c)).1 = advance^[D] z := by
  induction D with
  | zero => rfl
  | succ D ih => rw [Function.iterate_succ_apply',step,ih,Function.iterate_succ_apply']

theorem cost_iteration (z : WalkData F) (D : ℕ) : (advance^[D] z).price = z.price := by
  induction D with
  | zero => rfl
  | succ D ih => rw [Function.iterate_succ_apply'];exact ih

theorem price_size (z : WalkData F) : (z.size:ℝ)+1 ≤ z.price := by
  unfold price
  nlinarith [Nat.cast_nonneg (α:=ℝ) z.pool.card, Nat.cast_nonneg (α:=ℝ) z.size]

theorem pay_build (f : I → WalkData F) (c : I → Recovery.Book F) (D : I → ℕ)
    (b : Budget T) (t : ∀ i, (D i:ℝ)*(f i).price ≤ T i)
    (v : ∀ i j, j < D i → (advance^[j] (f i)).Chargeable) :
    Paid F (fun i => ((f i,c i),D i)) (fun i => (f i).build (c i) (D i)) T := by
  let U := fun i => (f i).price
  let state := fun i j => step^[j] (f i,c i)
  have h : Budget U := fun i =>
    (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (f i).size)).trans (f i).price_size
  apply Paid.snd (d:=fun i => state i (D i))
  refine Paid.loop (n:=D) (s:=state) b h 1 ?_ Paid.input.snd Paid.input.fst ?_
  · simpa only [Nat.cast_one,one_mul] using t
  have m : Budget (fun i : Tick D => U i.1) := fun i => h i.1
  have a := pay_step (fun i : Tick D => state i.1 i.2.val) m
    (by intro i;rw [show (state i.1 i.2.val).1 = _ from iteration _ _ _,cost_iteration])
    (by intro i;rw [show (state i.1 i.2.val).1 = _ from iteration _ _ _];exact v _ _ i.2.isLt)
  exact Paid.input.snd.seq (a.congr (fun i => by unfold state;rw [Function.iterate_succ_apply']))

end WalkData
end

/-! A simultaneous partition of the axes is read from the owner column. Buckets enumerate exactly the axes in the named cell. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D r m N t k : ℕ}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
open Recovery Recovery.Labels Substitute Substitute.Pool
variable {δ β : ℝ} {p₀ : Recovery.Book.Solver F} {y₀ : Labels.Name (Recovery.Book F)}
  {v₀ : Mem F}
variable {z : WalkData F} {book : Recovery.Book F}

namespace WalkData

structure Aligned (z : WalkData F) (a : Partition n) (γ : Fin n → Bool) : Prop where
  dim : z.size = n
  pin : ∀ i : Fin n, z.owner i.val = (a.pin i).val
  row : ∀ i : Fin n, z.sides i.val = γ i

structure Captured (z : WalkData F) (u : Fin n → Pile F) (p : Fin n → ℤ)
    (L : Set (Fin n)) : Prop where
  saved : ∀ i ∈ L, Pile.Same (u i) (z.piles i.val)
  price : ∀ i ∈ L, z.prices i.val = p i

namespace Aligned
variable (v₁ : z.Aligned a γ) (e : a.area j = L)
include v₁

theorem owns (j : Fin n) (i : Fin n) : z.owner i.val = j.val ↔ i ∈ a.area j :=
  by rw [v₁.pin i,Fin.val_inj];rfl

theorem bound (i : Fin n) : i.val < z.size := i.isLt.trans_eq v₁.dim.symm

theorem descent (i : Fin n) : z.move i.val = z.openAt (a.pin i).val :=
  congrArg z.openAt (v₁.pin i)

theorem equation (j : Fin n) (h : a.pin j = j) :
    z.writeHere j.val = z.openAt j.val := by
  simp only [writeHere,v₁.pin j,h,decide_true,Bool.true_and]

include e

theorem names : NR53.Names (z.bins j.val) (fun i : ↥L => i.val.val) := by
  refine named_preimages (fun _ _ h => Subtype.ext (Fin.ext h)) (fun i => v₁.bound i.val) ?_
  intro k h
  let i : Fin n := ⟨k,h.trans_eq v₁.dim⟩
  rw [show z.owner k = j.val ↔ i ∈ a.area j from v₁.owns _ i,e]
  refine ⟨fun r => ⟨⟨i,r⟩,rfl⟩,?_⟩
  rintro ⟨r,w⟩
  exact (show r.val = i from Fin.ext w) ▸ r.property

theorem length : (z.bins j.val).1 ≤ n := by
  rw [(v₁.names e).count]
  exact (Fintype.card_le_of_injective (fun i : ↥L => i.val) Subtype.val_injective).trans_eq
    (Fintype.card_fin n)

theorem narrow (small : TwoAxes L) : (z.bins j.val).1 ≤ 2 := by
  obtain ⟨u,w,f⟩ := small
  rw [(v₁.names e).count,← Set.toFinset_card]
  have v : L.toFinset ⊆ {u,w} := fun i r => by
    simp only [mem_insert,mem_singleton]
    exact f i (Set.mem_toFinset.mp r)
  exact (card_le_card v).trans ((card_insert_le _ _).trans_eq (by simp))

end Aligned

end WalkData

/-! A nonbinary cell has a row on which to charge its page. A two-axis cell can always be identified through its bucket. -/
namespace WalkData.Aligned
variable (v₁ : z.Aligned a γ) (e : a.area j = L)

include v₁ e

theorem pair (few : (z.bins j.val).1 ≤ 2) (held : j ∈ L)
    (d : i ∈ L) (g : i ≠ j) :
    TwoAxes L ∧ z.other j.val = i.val := by
  let b := z.bins j.val
  have c (k : Fin n) (h : k ∈ L) : b.2 0 = k.val ∨ b.2 1 = k.val := by
    obtain ⟨u,t,w⟩ := (v₁.names e).member ⟨k,h⟩
    rcases (show u = 0 ∨ u = 1 from by omega) with rfl|rfl
    · exact Or.inl w
    exact Or.inr w
  have y := c j held
  have x := c i d
  have h : i.val ≠ j.val := fun w => g (Fin.ext w)
  have p : (b.2 0 = i.val ∧ b.2 1 = j.val) ∨ (b.2 0 = j.val ∧ b.2 1 = i.val) := by
    grind
  constructor
  · refine ⟨i,j,fun k a => ?_⟩
    have a₀ := c k a
    rw [← Fin.val_inj,← Fin.val_inj]
    grind
  change (if b.2 0 = j.val then b.2 1 else b.2 0) = i.val
  grind

theorem roomy (big : 2 < (z.bins j.val).1) (q : Phys.binary γ L) :
    0 < (Bands.rows γ L).card := by
  by_contra h
  have all (k : Fin n) (w : k ∈ L) : γ k = false := by
    by_contra a
    exact h (card_pos.mpr ⟨k,in_rows.mpr ⟨w,Bool.eq_true_of_not_eq_false a⟩⟩)
  exact big.not_ge (v₁.narrow e (q all))

theorem row_count : (z.bank j.val).card = (Bands.rows γ L).card := by
  have p := v₁.dim
  subst n
  have q : γ = fun i : Fin z.size => z.sides i.val := funext (fun i => (v₁.row i).symm)
  have r : {i : Fin z.size | z.owner i.val = j.val} = L :=
    (Set.ext (v₁.owns j)).trans e
  rw [bank,r,q]

variable {a' : Partition n}

theorem opened (r : z.writeHere j.val = true) (b : Phys.binary γ L)
    (d : Displayed (z.layout j.val) a' γ p u j L) :
    (z.size:ℝ) ≤ z.priceAt j.val ∧
    Packing.area (z.layout j.val).board ≤ z.priceAt j.val := by
  have t := v₁.roomy e (of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp r).2).1) b
  rw [priceAt,v₁.row_count e,v₁.dim]
  have c : (1:ℝ) ≤ (Bands.rows γ L).card := by exact_mod_cast t
  have w := mul_le_mul_of_nonneg_left c (show 0 ≤ (n:ℝ)+2 by positivity)
  constructor
  · linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact d.area.trans (by linarith)

end WalkData.Aligned

/-! Reading the previous pointers, lengths and scalar prices simultaneously yields exactly the children of each open card. -/
section
variable {a' : Partition n} {τ : Fin n → Fin n}

namespace WalkData.Aligned
variable (u₁ : z.Aligned a γ) (e : a.area j = L)
  (c : z.Captured u p L) (w : z.openAt j.val = true)

include u₁ e

theorem steps (v : i ∈ L) : z.move i.val = z.openAt j.val := by
  rw [u₁.descent,show a.pin i = j by rwa [← e] at v]

theorem stays (stop : z.openAt j.val ≠ true) (m : i ∈ L) :
    z.advance.owner i.val = j.val := by
  have g := (u₁.owns j i).mpr (e.symm ▸ m)
  change tab 0 z.size z.nextPin i.val = _
  rw [tab_in _ _ (u₁.bound i),nextPin,u₁.steps e m,ite_eq_right stop,g]

include c

theorem retained (stop : z.openAt j.val ≠ true) :
    z.advance.Captured u p L := by
  constructor
  · intro i m
    change Pile.Same _ (tab (blankPile F) z.size z.down i.val)
    rw [tab_in _ _ (u₁.bound i),down,u₁.steps e m,ite_eq_right stop]
    exact c.saved i m
  intro i m
  change tab 0 z.size z.nextPrice i.val = _
  simp only [tab_in _ _ (u₁.bound i),nextPrice,u₁.steps e m,ite_eq_right stop,c.price i m]

include w

theorem has_head (d : j ∈ L) : 0 < (u j).2.1 := by
  have t := of_decide_eq_true (Bool.and_eq_true_iff.mp w).2
  rw [(c.saved _ d).height]
  exact Nat.zero_lt_of_lt t

theorem moves (g : B.Points u L) (m : i ∈ L) :
    z.advance.owner i.val = (B.pin i).val := by
  change tab 0 z.size z.nextPin i.val = _
  rw [tab_in _ _ (u₁.bound i),nextPin,u₁.steps e m,ite_eq_left w,
    ← (c.saved _ m).last (g.exists_at i m),g.head _ m]

theorem lowered (g : B.Points u L) (d : B.Inside s j L P)
    (l : ∀ i ∈ L, (u i).1 = t)
    (r : ∀ i ∈ L, p i = stretch B.price j t i) (m : i ∈ centers B.pin L) :
    z.advance.Captured B.old B.price (B.cell i) := by
  constructor
  · intro k b
    have v := d.subset _ m b
    change Pile.Same _ (tab (blankPile F) z.size z.down k.val)
    rw [tab_in _ _ (u₁.bound k),down,u₁.steps e v,ite_eq_left w]
    exact (g.from_old k v).trans ((c.saved k v).prev (g.exists_at k v))
  intro k b
  have v := d.subset _ m b
  have x := (u₁.owns j k).mpr (e.symm ▸ v)
  change tab 0 z.size z.nextPrice k.val = _
  simp only [tab_in _ _ (u₁.bound k),nextPrice,u₁.steps e v,ite_eq_left w,x,c.price _ v,
    ← (c.saved k v).len,l _ v,r _ v]
  by_cases q : j = k
  · simp [q,stretch]
  simp [stretch,q,show j.val ≠ k.val from fun p => q (Fin.ext p)]

end WalkData.Aligned

/-! A pass names a child within the same old cell and preserves every closed cell. -/
namespace WalkData

def District (z : WalkData F) (γ : Fin n → Bool) (s π : Fin n → ℤ)
    (j : Fin n) (L : Set (Fin n)) : Prop :=
  ∃ u p P, z.Captured u p L ∧ Shelf s p u j L P ∧
    ThinPile γ u L ∧ Past u π p j L

def Districts (z : WalkData F) (a : Partition n) (γ : Fin n → Bool)
    (s π : Fin n → ℤ) : Prop :=
  ∀ j, a.pin j = j → z.District γ s π j (a.area j)

structure Finer (z : WalkData F) (a : Partition n) (τ : Fin n → Fin n) : Prop where
  read : ∀ i, z.advance.owner i.val = (τ i).val
  same : ∀ i, a.pin (τ i) = a.pin i

theorem Districts.slender (d : z.Districts a γ s π) : a.Slender γ := by
  intro i v
  obtain ⟨_,_,_,_,_,g,_⟩ := d i v
  exact g.small

theorem Districts.finer (d : z.Districts a γ s π) (v : z.Aligned a γ) :
    ∃ τ, z.Finer a τ := by
  have all (i : Fin n) :
      ∃ k : Fin n, z.advance.owner i.val = k.val ∧ a.pin k = a.pin i := by
    let j := a.pin i
    have u : a.pin j = j := a.fixed i
    have m : i ∈ a.area j := rfl
    by_cases w : z.openAt j.val = true
    · obtain ⟨u,p,P,c,f,h,r⟩ := d j u
      cases f with
      | flat held _ empty _ =>
        exact ((v.has_head rfl c w held).ne' ((r _ held).1.head.mp (empty _ held))).elim
      | @high _ _ _ _ _ B _ _ _ _ _ _ g b _ _ _ =>
        exact ⟨B.pin i,v.moves rfl c w g m,(b.child i m).1⟩
    exact ⟨j,v.stays rfl w m,u⟩
  choose τ h t using all
  exact ⟨τ,h,t⟩

namespace Finer
variable (y : z.Finer a τ)
include y

theorem owns (i : Fin n) (e : a.area j = L) :
    τ i ∈ L ↔ i ∈ L := by
  rw [← e]
  exact iff_of_eq (congrArg (· = j) (y.same i))

theorem on_card (e : a.area j = L) (v : z.Aligned a γ) (c : z.Captured u p L)
    (w : z.openAt j.val = true) (g : B.Points u L) (m : i ∈ L) :
    τ i = B.pin i := Fin.ext ((y.read i).symm.trans (v.moves e c w g m))

theorem child (e : a.area j = L) (v : z.Aligned a γ) (c : z.Captured u p L)
    (w : z.openAt j.val = true) (g : B.Points u L) (b : B.Inside s j L P)
    (m : i ∈ centers B.pin L) : {k | τ k = i} = B.cell i := by
  ext k
  change τ k = i ↔ B.pin k = i
  by_cases h : k ∈ L
  · rw [y.on_card e v c w g h]
  exact iff_of_false (fun q => h ((y.owns k e).mp (q.symm ▸ m.1)))
    (fun q => h (b.subset _ m q))

end Finer

end WalkData

end

end

end NR53.Branched.Rescan.Period
