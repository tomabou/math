import NR15.Tier.RzLegs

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

variable {a : Fin n → Fin n} {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {u : Fin n → Fin n → F} {h₁ : Fin n → Pile F} {μ : Mem Bool}

structure Region (X : Set (Fin n)) (root f g : Fin n → Fin n) : Prop extends Lot X root f where
  groups : ∀ i, i ∈ X ↔ g i ∈ X
  leaves : ∀ i ∉ X, root i ∉ X

theorem Region.tree (v : Region X root f g) (e : Phys.Tree K root h₁ i L u) (q : L ⊆ X) :
    Phys.Tree K (restricted X root) h₁ i L u := by
  induction e with
  | @leaf _ j _ _ k t b z y =>
    refine .leaf k (fun i => ?_) b z y
    rw [t,restricted,restricted,ite_eq_left (q k)]
    split
    · rfl
    rename_i a
    exact iff_of_false (fun h => v.leaves _ a (h.symm ▸ v.label _ (q k)))
      (fun h => a (h.symm ▸ v.label _ (q k)))
  | node k t b c _ w y ih => exact .node k t b c (fun _ h => ih _ h ((b _ h).trans q)) w y

def mask (z : Cabinet F) (μ : Mem Bool) : Roll.Layer F :=
  let x := Roll.layer z
  (x.1,x.2.1,tab (blankPile F) x.1.1.1 fun i => if μ i then x.2.2 i else blankPile F)

def bundle (z : Cabinet F) (μ : Mem Bool) := Collect.extract (mask z μ)

def Marked (X : Set (Fin n)) (μ : Mem Bool) := ∀ i : Fin n, μ i.val = true ↔ i ∈ X

theorem marked_mem (v : Region X root f g) (s : ∀ i, g (g i) = g i) (i : Fin n) :
    g i ∈ centers g X ↔ i ∈ X := by
  rw [v.groups i]
  exact and_iff_left (s i)

theorem masked (q : (Repair.printed z).1.1 = n) (e : Proper n z)
    (v : Region X root f (currentPin n z)) (s : ∀ i, currentPin n z (currentPin n z i) = currentPin n z i)
    (u : Marked X μ) :
    Collect.Covers (mask z μ) (currentPin n z) (evalAt n z.1.1.1.2)
      (piles n z) (centers (currentPin n z) X) := by
  have t := shown q e
  have h (i : Fin n) : i.val < (Roll.layer z).1.1.1 := i.isLt.trans_eq t.size.symm
  refine ⟨q,fun i _ => t.head i,fun i _ => t.price i,?_,?_⟩
  · intro i a
    dsimp only [mask]
    rw [tab_in _ _ (h i),ite_eq_left ((u i).mpr ((marked_mem v s i).mp a))]
    exact t.saved i
  intro i a
  dsimp only [mask]
  rw [tab_in _ _ (h i),ite_eq_right (fun b => a ((marked_mem v s i).mpr ((u i).mp b)))]
  rfl

structure Extracted (z : Cabinet F) (μ : Mem Bool) (X : Set (Fin n)) (root : Fin n → Fin n)
    (J : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F))
    (α : Spin.Structure (Fin n)) (Y : FamilyOut F (Fin n))
    (A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) : Prop where
  count : (bundle z μ).1 = α.nodes
  zone : α.zone = X
  ordinary : respects (restricted X root) α
  keyed : Keyed α (currentPin n z)
  kept : Kept (orderTag n (bundle z μ)).Known false 0 α
      (leafPrice n z) (evalAt n z.1.1.1.2) (Branched.signs (shade n z)) Y A
  samples : Samples X A (fun i => M (axis F i)) (blocked (currentPin n z) J)

set_option maxHeartbeats 750000 in
theorem produce (q : (Repair.printed z).1.1 = n) (e : Proper n z)
    (v : Region X root f (currentPin n z))
    (t : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (u : Marked X μ) :
    ∃ α Y A, Extracted z μ X root (Uncut.change K M) M α Y A := by
  obtain ⟨P,m⟩ := t.shelfFamily
  have w := masked q e v t.fixed u
  let a := currentPin n z
  have past (k) (_ : k ∈ centers a X) : Past (piles n z) (leafPrice n z)
      (evalAt n z.1.1.1.2) k (part a k) := by
    intro i h
    rw [leafPrice,startPrices,show currentPin n z i = k from h]
    exact ⟨t.valid _,rfl⟩
  have tree (k) (h : k ∈ centers a X) := v.tree (t.trees k h.2)
    (fun i b => (v.groups i).mpr ((show currentPin n z i = k from b).symm ▸ h.1))
  obtain ⟨j,_⟩ := Collect.ByOwner.records (T:=P) (b₀:=Collect.start (mask z μ))
    v.binary (Retie.sign_odd (shade n z)) w (fun k h => m _ h.2) tree past (Nat.lt_succ_self _)
  rw [show currentPin n z ⁻¹' centers (currentPin n z) X = X from Set.ext (marked_mem v t.fixed)] at j
  obtain ⟨_,α,Y,A,len,r,p,sub,same,k,_,h⟩ := j
  have l : (bundle z μ).1 = α.nodes := by
    change 0 + α.nodes = (bundle z μ).1 at len
    rwa [zero_add,eq_comm] at len
  refine ⟨α,Y,A,l,r,p,?_,k _ (.refl _),h⟩
  intro i f j
  refine ⟨sub _ _,fun g => same i (r ▸ f) j ?_ g⟩
  rw [v.groups j,← g,← v.groups i,← r]
  exact f


variable {J : Matrix (Fin n) (Fin n) F} {fees : Mem ℤ}

namespace Extracted

variable (v : Extracted z μ X root J M α Y A)
include v

theorem restricted_real : respects root α := by
  have s {β : Spin.Structure (Fin n)} (e : β.zone ⊆ X) (w : respects (restricted X root) β) :
      respects root β := by
    induction β with
    | void => trivial
    | pair i j =>
      change restricted X root i = restricted X root j at w
      rw [restricted,restricted,ite_eq_left (e (by simp [Structure.zone])),
        ite_eq_left (e (by simp [Structure.zone]))] at w
      exact w
    | merge _ _ a b => exact ⟨a (Set.subset_union_left.trans e) w.1,b (Set.subset_union_right.trans e) w.2⟩
    | stretchBy _ _ a => exact a e w
  exact s v.zone.subset v.ordinary

theorem entry (d : i ∈ X) : mat A (axis F i) = M (axis F i) := by
  change (vac (A 1))⁻¹ • firstVec (A (basisElt F i)) = _
  rw [v.kept.taped.built.confined.one,v.samples.axis_at i d,map_one,inv_one,one_smul,first_atom]

theorem plates (d : i ∈ X) (e : k ∈ X) :
    physical (form A) i k = blocked (currentPin n z) J i k := by
  have a := v.kept.taped.built
  have h := v.samples.project a.confined.one (silent F n) d e
  have s : (silent F n).val (M (axis F i)) (M (axis F k)) = 0 := by
    rw [← Phys.columns (M (axis F i)),← Phys.columns (M (axis F k)),map_sum (silent F n).val,LinearMap.sum_apply]
    apply sum_eq_zero
    intro a _
    rw [map_smul,LinearMap.smul_apply,map_sum]
    simp [silent_eq]
  rwa [silent_entry a.operator a.confined.one,s,zero_add] at h

theorem raw : RawAt α A J := by
  intro i j h
  have m := Structure.member h
  rw [v.plates (v.zone ▸ m.1) (v.zone ▸ m.2)]
  exact (ite_eq_left (v.keyed.local _ _ h)).symm

theorem normalize (d : α.uniform (Branched.signs (shade n z)))
    (a : ∀ i ∈ X, leafPrice n z i = fees i.val) :
    ∃ Q Y B D, Retie.Between (shade n z) (evalAt n z.1.1.1.2) Q (mat A) (mat B) D ∧
      Kept (orderTag n (Retie.next n (bundle z μ) fees)).Known true 0 α
        (evalAt n fees) Q (Branched.signs (shade n z)) Y B ∧
      RawAt α B J ∧ (∀ i ∉ X, Q i = evalAt n z.1.1.1.2 i) ∧
      Restitch.Played (orderTag n (Retie.next n (bundle z μ) fees)) X (evalAt n fees) ∧
      Internal (currentPin n z) D := by
  have v₀ := v.kept.adjust (π':=evalAt n fees) (q:=evalAt n z.1.1.1.2) (t:=Branched.signs (shade n z))
    (Branched.sign_odd _) (fun i h => ⟨a _ (v.zone ▸ h),rfl,rfl⟩)
  obtain ⟨Q,Y,B,H,D,t,e,_,w,r,q,p⟩ := Retie.replay_part v₀ v.count (fees:=fees) (fun _ => rfl) d silent_legal silent_blank
  have u := v.kept.taped.built
  have b := rawAt e.taped.built w
  rw [r,silent_entry u.operator u.confined.one] at b

  rw [v.zone] at p q
  refine ⟨_,_,_,_,t,e,fun i j h => (v.raw i j h).trans (b i j h),q,p,?_⟩
  exact t.pull.recover (local_built e.taped.built v.keyed.local)
    (mat_bij e.taped.built.operator (vac_ne e.taped.built.confined.one)).1
    (local_built u v.keyed.local)

end Extracted
end NR53.Repair.Actual.Middle.Veil
