import NR15.Tier.RyReview

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r p h n m l o j d W : ℕ}
  {T : Selection r} {book : Layout p T n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ} {u : ι → Review.Data F}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}


structure Lot (X : Set (Fin n)) (root f : Fin n → Fin n) : Prop where
  both : ∀ i ∈ X, f i ∈ X
  fresh : ∀ i ∈ X, f i ≠ i
  invol : ∀ i ∈ X, f (f i) = i
  label : ∀ i ∈ X, root i ∈ X
  tied : ∀ i ∈ X, root (f i) = root i
  same : ∀ i ∈ X, ∀ j ∈ X, root i = root j → i = j ∨ f i = j
  idemp : ∀ i ∈ X, root (root i) = root i

structure Catalog (X : Set (Fin n)) (root f : Fin n → Fin n)
    (book : Layout p T n) : Prop where
  zone : X = Set.range book.leg
  head : ∀ i b, root (book.leg (i,b)) = book.leg (i,true)
  mate : ∀ i b, f (book.leg (i,b)) = book.leg (i,!b)

namespace Lot

theorem catalog (m : Lot X root f) :
    ∃ (p : ℕ) (book : Layout p (∅ : Selection 0) n), Catalog X root f book := by
  let C := {i : Fin n // i ∈ X ∧ root i = i}
  let p := Fintype.card C
  let e : Fin p ≃ C := (Fintype.equivFin C).symm
  let a := fun i : Fin p => (e i).val
  let leg := fun t : Fin p × Bool => if t.2 then a t.1 else f (a t.1)
  have l i : a i ∈ X := (e i).property.1
  have r i : root (a i) = a i := (e i).property.2
  have q i b : root (leg (i,b)) = a i := by
    cases b
    · exact (m.tied _ (l i)).trans (r i)
    exact r i
  have w : Function.Injective leg := by
    rintro ⟨i,b⟩ ⟨j,c⟩ x
    have t := (q i b).symm.trans ((congrArg root x).trans (q j c))
    have d : i = j := e.injective (Subtype.ext t)
    subst j
    have n := m.fresh _ (l i)
    cases b <;> cases c <;> first | rfl | exact False.elim (n x) | exact False.elim (n x.symm)
  let y : Layout p (∅ : Selection 0) n :=
    ⟨leg,fun i => Fin.elim0 i.val,w,fun i => Fin.elim0 i.val,fun _ j => Fin.elim0 j.val⟩
  refine ⟨_,y,Set.ext (fun i => ⟨?_,?_⟩),q,?_⟩
  · intro vi
    obtain ⟨j,z⟩ := e.surjective ⟨root i,m.label i vi,m.idemp i vi⟩
    have h : a j = root i := congrArg Subtype.val z
    rcases m.same _ (l j) i vi ((r j).trans h) with v|v
    · exact ⟨(j,true),v⟩
    exact ⟨(j,false),v⟩
  · rintro ⟨⟨j,b⟩,rfl⟩
    cases b
    · exact m.both _ (l j)
    exact l j
  intro i b
  cases b
  · exact m.invol _ (l i)
  rfl

end Lot

namespace Catalog
variable (v : Catalog X root f book)
include v

theorem inside (i : Fin p) (b : Bool) : book.leg (i,b) ∈ X := by
  rw [v.zone]
  exact ⟨_,rfl⟩

theorem aligned (q : α.zone = X) (d : respects root α) : Branched.Aligned book α := by
  refine ⟨q.trans v.zone,?_⟩
  intro V
  suffices ∀ β : Spin.Structure (Fin n), β.zone ⊆ X → respects root β → β.Closed (book.order V) from
    this _ q.subset d
  have eq (i j : Fin n) (yi : i ∈ X) (yj : j ∈ X) (e : root i = root j) :
      i ∈ book.order V ↔ j ∈ book.order V := by
    rw [v.zone] at yi yj
    obtain ⟨⟨x,b⟩,rfl⟩ := yi
    obtain ⟨⟨y,c⟩,rfl⟩ := yj
    rw [v.head,v.head] at e
    have t : x = y := congrArg Prod.fst (book.pair e)
    subst y
    have h (a : Bool) : book.leg (x,a) ∈ book.order V ↔ x ∈ V := by
      rw [book.real]
      exact ⟨fun ⟨i,m,b,z⟩ => by rw [show x = i from congrArg Prod.fst (book.pair z)]; exact m,
        fun m => ⟨_,m,_,rfl⟩⟩
    rw [h,h]
  intro β
  induction β with
  | void => exact fun _ _ => trivial
  | pair a b => exact fun u h => eq a b (u (by simp [Structure.zone])) (u (by simp [Structure.zone])) h
  | merge _ _ l r => exact fun u h => ⟨l ((Set.subset_union_left).trans u) h.1,
      r ((Set.subset_union_right).trans u) h.2⟩
  | stretchBy _ _ h => exact h

theorem names (q : ∀ i ∈ X, labels i.val = (root i).val)
    (e : ∀ i ∈ X, mates i.val = (f i).val) :
    LegNames book labels mates :=
  ⟨fun i b => (q _ (v.inside i b)).trans (congrArg Fin.val (v.head i b)),
    fun i b => (e _ (v.inside i b)).trans (congrArg Fin.val (v.mate i b))⟩

theorem twin (q : ∀ i ∈ X, σ i = σ (f i)) : Branched.Twin book σ := by
  intro i
  rw [q _ (v.inside i false),v.mate]
  rfl

end Catalog

def restricted (X : Set (Fin n)) (root : Fin n → Fin n) (i : Fin n) :=
  if i ∈ X then root i else i

theorem Lot.binary (v : Lot X root f) : Binary (restricted X root) := by
  intro i j k e h a b
  have s (x : Fin n) (e : restricted X root x = restricted X root j) (a : x ≠ j) :
      x ∈ X ∧ j ∈ X ∧ root x = root j := by
    unfold restricted at e
    split_ifs at e with c d w
    · exact ⟨c,d,e⟩
    · exact (d (e ▸ v.label _ c)).elim
    · exact (c (e.symm ▸ v.label _ w)).elim
    · exact (a e).elim
  obtain ⟨x,y,u⟩ := s i e a
  obtain ⟨z,_,t⟩ := s k h b
  exact ((v.same _ y _ x u.symm).resolve_left (Ne.symm a)).symm.trans
    ((v.same _ y _ z t.symm).resolve_left (Ne.symm b))

theorem Catalog.receipts (v : Catalog X root f book) (s : Assigned book X P Q)
    (t : ∀ i ∉ X, root i ∉ X) (y : ∀ i ∉ X, Q i = P i) :
    Payments root Q P := by
  intro i a
  by_cases e : i ∈ X
  · rw [v.zone] at e
    obtain ⟨⟨j,b⟩,rfl⟩ := e
    cases b
    · rw [v.head,add_comm,add_comm (P _)]
      exact s j (v.inside j _)
    exact (a (v.head j true).symm).elim
  rw [y _ e,y _ (t _ e)]

theorem Catalog.rates {a : Layout p (∅ : Selection 0) n}
    (v : Catalog X root f a) (t : ∀ i ∈ X, Even (P i + P (f i))) :
    ∃ (h : ℕ) (U : Selection p) (w : Fin p → ℤ) (L : Prices 0 h), Rates a U w L P := by
  refine ⟨0,∅,fun i => (P (a.leg (i,false)) + P (a.leg (i,true))) / 2,⟨0,fun _ => ∅,0⟩,
    fun i => ?_,fun i => Fin.elim0 i.val⟩
  have r := t _ (v.inside i false)
  rw [v.mate,Bool.not_false] at r
  rw [pairFee,ite_eq_right (Finset.notMem_empty i)]
  obtain ⟨k,h⟩ := r
  omega

end NR53.Repair.Actual.Middle.Veil
