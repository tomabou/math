import WLMI.Arrays.RibbonRangeCost
import WLMI.Distances.PortalOpen

/-! # A fixed spanning panel for the red columns

The identities are preserved by every pivot, even if a pivot is
represented by deferred operations across several phases.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Spine
open Function Finset Gauss WLMI.Flag Skin Copanel
variable {K : Type} [Field K] {n r k m h l a t : ℕ}
  {i j : Fin n} {e : Fin (n+n)} {A : Pack K n r}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}

abbrev Panel (K : Type) (n r : ℕ) := (Fin r → Fin n) × Tab K r n
def Spans (P : Panel K n r) (D : Tab K n (n+n)) :=
  ∀ i j, ∑ k, D i (tag1 (P.1 k)) * P.2 k j = D i (tag1 j)

variable {P : Panel K n r}

theorem Spans.pivot (hp : Spans P D) (i : Fin n) (e : Fin (n+n)) :
    Spans P (WLMI.pivot D i e) := by
  intro u j
  by_cases he : u = i
  · simp only [WLMI.pivot,he,ite_true,div_mul_eq_mul_div,← Finset.sum_div,hp i j]
  · simp only [WLMI.pivot,he,ite_false,sub_mul,mul_assoc,div_mul_eq_mul_div,Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum,← Finset.sum_div,hp i j,hp u j]

theorem Spans.transport {C : Tab K n (n+n)} (hp : Spans P D) (hv : Represents D C) :
    Spans P C := by
  intro i j
  let f : Option (Fin r) → Fin (n+n) := fun x => tag1 ((x.map P.1).getD j)
  let c : Option (Fin r) → K := fun x => (x.map (fun u => P.2 u j)).getD (-1)
  have he (X : Tab K n (n+n)) (p : Fin n) :
      (∑ u, c u * X p (f u)) = 0 ↔ (∑ k, X p (tag1 (P.1 k)) * P.2 k j) = X p (tag1 j) := by
    rw [Fintype.sum_option]
    simp only [c,f,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,neg_one_mul]
    rw [add_comm,← sub_eq_add_neg,sub_eq_zero]
    simp [mul_comm]
  exact (he C i).mp ((hv _ f c).mp (fun u => (he D u).mpr (hp u j)) i)

def choose (j : Fin n) (e : Fin (n+r)) : Fin n :=
  Sum.elim id (fun _ => j) ((slot n r).symm e)

def panel (j : Fin n) (Y : Mat K r n) (v : Fin r → Fin (n+r)) : Panel K n r :=
  (choose j ∘ v,(Normalize.minor (guide Y) v)⁻¹ * Y)

theorem panel_ok {v : Fin r → Fin (n+r)} {q : Wt n} (j : Fin n)
    (hp : ∀ i, 0 < q i)
    (hv : ∀ e, Normalize.Sees (guide A.2.1) (zeros q r) v e) :
    Spans (panel j A.2.1 v) (front (view A)) := by
  let M := Normalize.minor (guide A.2.1) v
  have h := core_ok hv
  intro i u
  have hg : (A.1*M*(M⁻¹*A.2.1)) i u = (A.1*A.2.1) i u :=
    congrArg (fun X : Mat K n n => X i u) (h.prod A.1)
  simp only [front,view,tag1,read_tag,Matrix.of_apply,ite_true,Skin.red,panel]
  apply Eq.trans _ hg
  conv_rhs => rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  change (A.1*A.2.1) i (choose j (v k)) * (M⁻¹*A.2.1) k u =
    (A.1*M) i k * (M⁻¹*A.2.1) k u
  by_cases hk : (M⁻¹*A.2.1) k u = 0
  · simp [hk]
  have hb : q u ≤ zeros q r (v k) := h.major k u hk
  obtain ⟨b,he⟩ := (slot n r).surjective (v k)
  cases b with
  | inl b =>
    congr 1
    unfold choose
    rw [← he,Equiv.symm_apply_apply]
    change (A.1*A.2.1) i b = _
    change lo r b = _ at he
    simp [M,Normalize.minor,← he,guide,Matrix.mul_apply]
  | inr b =>
    change hi n b = _ at he
    simp [zeros,← he] at hb
    exact ((hp u).not_ge hb).elim

def blueFree (b : Lab n (n+n)) (j : Fin n) := !(decide (b j = some (tag0 j)))

theorem blue_iff (hv : Valid (front (view A)) (partition K n) S)
    (hb : S.2.1 = partition K n) (j : Fin n) :
    blueFree S.2.2 j = true ↔ tag0 j ∉ picked S.1.2 := by
  rw [hv.same,mem_picked]
  constructor
  · rintro ht ⟨i,hi⟩
    have hh := hv.bb _ _ hi i
    rw [hb] at hh
    have he : i = j := by
      by_contra hn; simp [partition,tag0,hn] at hh
    subst i; simp [blueFree,hi] at ht
  · intro h
    have he : S.2.2 j ≠ some (tag0 j) := fun h' => h ⟨_,h'⟩
    simp [blueFree,he]

theorem blue_le (hv : Valid (front (view A)) (partition K n) S)
    (hb : S.2.1 = partition K n) (hf : Layer.defect S ≤ r) :
    #(univ.filter fun j => blueFree S.2.2 j = true) ≤ r+r := by
  let B := univ.filter fun j => ¬ blueFree S.2.2 j = true
  let C := (picked S.1.2).filter fun e => ¬(untag e).2 = true
  have he : #C ≤ #B := by
    apply card_le_card_of_injOn (fun e => (untag e).1)
    · intro e hx
      obtain ⟨hm,hn⟩ := mem_filter.mp hx
      have hu : tag0 (untag e).1 = e := by
        have := Bool.eq_false_iff.mpr hn
        exact (congrArg tag (Prod.ext rfl this.symm : ((untag e).1,false) = untag e)).trans (tag_read e)
      exact mem_filter.mpr ⟨mem_univ _,fun h => (blue_iff hv hb _).mp h (by rwa [hu])⟩
    · intro e hx f hy he
      have h₁ := Bool.eq_false_iff.mpr (mem_filter.mp hx).2
      have h₂ := Bool.eq_false_iff.mpr (mem_filter.mp hy).2
      simpa using congrArg tag (Prod.ext he (h₁.trans h₂.symm) : untag e = untag f)
  have hr := red_le hv.common.1
  have ha := card_filter_add_card_filter_not (s := picked S.1.2) (fun e => (untag e).2 = true)
  have hc := card_filter_add_card_filter_not (s := univ) (fun j => blueFree S.2.2 j = true)
  rw [card_univ,Fintype.card_fin] at hc
  unfold B C at he
  unfold reds at hr
  unfold Layer.defect at hf
  omega

end WLMI.Spine
end

/-! # A narrow factorization shared between the price graph and blocking search -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Spine
open Function Finset Gauss WLMI.Flag Skin Copanel
variable {K : Type} [Field K] {n r k m h l a t : ℕ}
  {i j : Fin n} {e : Fin (n+n)} {A : Pack K n r}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}

open Delay
abbrev Pairing (K : Type) (n r : ℕ) := Panel K n r × (Fin (r+r) → Fin n) × Tab K (r+r) n
def plan (P : Panel K n r) (g : Fin (r+r) → Fin n) (a : Colors n) : Pairing K n r :=
  (P,g,Wood.map g a)
def arrange (j : Fin n) (P : Panel K n r) (b : Lab n (n+n)) : Pairing K n r :=
  plan P (Normalize.pack j (r+r) id (blueFree b)) (blueFree b)

abbrev span (r : ℕ) := r+(r+r)
def material (F : Pairing K n r) : Tab K (span r) (n+n) :=
  Half.join (fun k => fun e => if (untag e).2 then F.1.2 k (untag e).1 else 0)
    (fun k => fun e => if (untag e).2 then 0 else F.2.2 k (untag e).1)
def basis (F : Pairing K n r) (D : Tab K n (n+n)) (i : Fin n) : Delay.Vec K (span r) :=
  Half.join (fun k => D i (tag1 (F.1.1 k))) (fun k => D i (tag0 (F.2.1 k)))

@[simp] theorem catL {X Y : Type} (u : Fin m → X → Y) (v : Fin n → X → Y) (i : Fin m) (x : X) :
    Half.join u v (Fin.castAdd n i) x = u i x := by rw [Half.joinL]
@[simp] theorem catR {X Y : Type} (u : Fin m → X → Y) (v : Fin n → X → Y) (i : Fin n) (x : X) :
    Half.join u v (Fin.natAdd m i) x = v i x := by rw [Half.joinR]

def Covers (F : Pairing K n r) (D : Tab K n (n+n)) (e : Fin (n+n)) :=
  ∀ i, Ribbon.value (material F) (basis F D i) e = D i e

variable {P : Panel K n r} {F : Pairing K n r}

theorem covers (hv : Valid (front (view A)) (partition K n) S) (hb : S.2.1 = partition K n)
    (hf : Layer.defect S ≤ r) (hp : Spans P D) (i : Fin n) (hu : S.2.2 (untag e).1 ≠ some e) :
    Covers (arrange i P S.2.2) D e := by
  intro u
  let a := blueFree S.2.2
  let g := Normalize.pack i (r+r) id a
  change Ribbon.value (material (plan P g a)) (basis (plan P g a) D u) e = _
  unfold Ribbon.value material basis
  rw [Fin.sum_univ_add]
  simp only [Half.joinL,Half.joinR,catL,catR,plan]
  have he := tag_read e
  cases hc : (untag e).2 with
  | true =>
    simp only [ite_true,mul_zero,sum_const_zero,add_zero,hp u (untag e).1]
    have hh : tag1 (untag e).1 = e :=
      (congrArg tag (Prod.ext rfl hc.symm : ((untag e).1,true) = untag e)).trans he
    rw [hh]
  | false =>
    have hh : tag0 (untag e).1 = e :=
      (congrArg tag (Prod.ext rfl hc.symm : ((untag e).1,false) = untag e)).trans he
    have ha : a (untag e).1 = true := by
      unfold a blueFree
      simp [hh,hu]
    have hg : Wood.Lists g a := Wood.enough i (blue_le hv hb hf)
    obtain ⟨k,hk,hh'⟩ := Wood.locate_ok g (hg _ ha)
    simp [Wood.map,ha,hk,hh',hh]

abbrev Boxes (K : Type) (n k m : ℕ) := Box K n (n+n) k m

def full (F : Pairing K n r) (z : Boxes K n k m) : Tab K (span r+k) (n+n) :=
  Half.join (material F) z.V
def row (F : Pairing K n r) (z : Boxes K n k m) (i : Fin n) : Delay.Vec K (span r+k) :=
  Half.join (basis F z.A i) (z.P i)
def factors (F : Pairing K n r) (z : Boxes K n k m) :
    Half.Part K n (n+n) (span r+k) :=
  (row F z,fun e j => full F z j e)

theorem Covers.recover {z : Boxes K n k m} (he : Covers F z.A e) (i : Fin n) :
    Ribbon.value (full F z) (row F z i) e = z.out i e := by
  unfold Ribbon.value full row
  rw [Fin.sum_univ_add]
  simp [Half.join]
  exact congrArg (fun a => a + ∑ j, z.P i j * z.V j e) (he i)

end WLMI.Spine
end

/-! # Building the panel indices and accessing one compressed row -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Spine
open Function Finset Gauss WLMI.Flag Skin
variable {K : Type} [Field K] {n r k m h l a t : ℕ}
  {i j : Fin n} {e : Fin (n+n)} {A : Pack K n r}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}

open Copanel (tag0 tag1)
open Model Model.Build Delay
variable [DecidableEq K] {P : Panel K n r} {F : Pairing K n r}

def blueCode : Build K (@blueFree n) (1+n*150) := by
  apply Build.limit
  · apply table; unfold blueFree tag0; chrom
  · norm_num; omega

def placeTime (n r : ℕ) := 10000*(n+1)*(r+1)
def arrangeCode (j : Fin n) :
    Build K (fun z : Panel K n r × Lab n (n+n) => arrange j z.1 z.2) (placeTime n r) := by
  let s : Build K (fun b : Lab n (n+n) => Normalize.pack j (r+r) id (blueFree b))
      (500*(n+1)*(r+1)) := by
    apply Build.limit
    · exact (Build.pair (table (f:=fun _ => id) (atom .snd)) blueCode).seq (Normalize.packCode j)
    · ring_nf; omega
  apply Build.limit
  · exact Build.pair (atom .fst) ((atom .snd).seq (Build.pair s
      ((Build.pair s blueCode).seq Wood.mapCode)))
  · unfold placeTime; ring_nf; omega

def materialCode : Build K (@material K _ n r) (placeTime n r) := by
  apply Build.limit
  · unfold material
    apply Half.combine
    · apply table; apply table
      apply branch; · chrom
      · chrom
      · exact atom .kzero
    · apply table; apply table
      apply branch; · chrom
      · exact atom .kzero
      · chrom
  · unfold placeTime; norm_num; ring_nf; omega

def basisCode : Build K
    (fun z : Pairing K n r × Tab K n (n+n) × Fin n => basis z.1 z.2.1 z.2.2)
      (1000*(r+1)) := by
  apply Build.limit
  · unfold basis tag1 tag0
    apply Half.combine
    · apply table; chrom
    · apply table; chrom
  · ring_nf; omega

def allTime (n r k : ℕ) := 15000*(n+1)*(r+k+1)
def fullCode : Build K
    (fun z : Pairing K n r × Boxes K n k m => full z.1 z.2) (allTime n r k) := by
  apply Build.limit
  · exact Half.combine ((atom .fst).seq materialCode) ((atom .snd).seq rightTable)
  · unfold allTime span placeTime; ring_nf; omega

def rowTime (r k m : ℕ) := 2000*(r+1+(k+1)*(m+1))
def rowCode : Build K
    (fun z : Pairing K n r × Boxes K n k m × Fin n => row z.1 z.2.1 z.2.2)
      (rowTime r k m) := by
  apply Build.limit
  · exact Half.combine ((Build.pair (atom .fst)
      (Build.pair (atom .snd).proj₁.proj₁ (atom .snd).proj₂)).seq basisCode)
      ((atom .snd).seq leftQuery)
  · unfold rowTime span queryBill; ring_nf; omega

def partTime (n r k m : ℕ) := 20000*(n+1)*(r+1+(k+1)*(m+1))
def factorsCode : Build K
    (fun z : Pairing K n r × Boxes K n k m => factors z.1 z.2) (partTime n r k m) := by
  apply Build.limit
  · apply Build.pair
    · apply table
      exact (Build.pair (atom .fst).proj₁ (Build.pair (atom .fst).proj₂ (atom .snd))).seq rowCode
    · exact Gauss.turn fullCode
  · unfold partTime rowTime allTime span; ring_nf; omega

end WLMI.Spine
end

/-! # Invariants of the delayed dictionary and the fixed target order -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Spine
open Function Finset Gauss WLMI.Flag Skin
variable {K : Type} [Field K] {n r k m h l a t : ℕ}
  {i j : Fin n} {e : Fin (n+n)} {A : Pack K n r}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}

open Model Model.Build Delay MM Sparse Layer LV WLMI.Ordering
variable [DecidableEq K] {L T d : ℕ} {w : Bits (n+n) l}
  {p q : Wt (n+n)} {o : Maps n (n+n)} {z : Thin K n (n+n)} {P : Panel K n r} {F : Pairing K n r}

abbrev Depot (K : Type) (n : ℕ) := Dict K n (n+n)
def Narrow (F : Pairing K n r) (c : Height (n+n)) (L : ℕ) :=
  ∀ e, L ≤ c e → ∀ D : Tab K n (n+n), Spans F.1 D → Covers F D e

structure Kept (L T : ℕ) (p : Wt (n+n)) (o : Maps n (n+n)) (F : Pairing K n r)
    (z : Thin K n (n+n)) : Prop where
  kept : Sparse.Kept L T p o z
  base : Spans F.1 z.A.1.A
  live : Spans F.1 z.A.1.out
  narrow : Narrow F z.C L
  right : ∀ i e, z.B.1.out i e ≠ 0 → i = (untag e).1 ∧ z.B.1.out i e = 1

theorem stayA {v : Depot K n} (hv : ¬last v.2.1 = true) (i : Fin n) (e : Fin (n+n)) :
    (Delay.next v i e).1.A = v.1.A := by
  simp only [Delay.next,ite_eq_right hv]
  split <;> rfl

theorem stayV {v : Depot K n} (hv : ¬last v.2.1 = true) (i : Fin n) (e : Fin (n+n)) :
    (Delay.next v i e).1.V = update (v.1.V : Tab K (outer n) (n+n)) v.2.1 (v.1.A i) := by
  ext u f
  rw [Box.V,stayA hv]
  have hh : (Delay.next v i e).1.items = update v.1.items v.2.1
      (Option.some (i,e,coefficient (v.1.out i e),diagonal (v.1.out i e))) := by
    simp only [Delay.next,ite_eq_right hv]; split <;> rfl
  rw [hh]
  by_cases he : u = v.2.1
  · subst u; erw [update_self,update_self]; rfl
  · erw [update_of_ne he,update_of_ne he]; rfl

theorem spansNext {v : Depot K n} (ha : Active v v.1.out)
    (hb : Spans P v.1.A) (hc : Spans P v.1.out) (i : Fin n) (e : Fin (n+n)) :
    Spans P (Delay.next v i e).1.A ∧ Spans P (Delay.next v i e).1.out := by
  rw [show_next ha]
  refine ⟨?_,hc.pivot i e⟩
  by_cases he : last v.2.1 = true
  · simp only [Delay.next,he,ite_true]
    change Spans P (push v.1 v.2.1 v.2.2 i e).out
    rw [Box.out,(push_ok ha rfl rfl i e).left]
    exact hc.pivot i e
  · rwa [stayA he]

theorem Narrow.drop (hs : Narrow F z.C L) (hd : d < L) (e : Fin (n+n)) :
    Narrow F (update z.C e d) L := by
  intro f hf
  have h : f ≠ e := by rintro rfl; simp at hf; omega
  rw [update_of_ne h] at hf
  exact hs _ hf

theorem unit_pivot {D : Tab K n (n+n)}
    (hu : ∀ i e, D i e ≠ 0 → i = (untag e).1 ∧ D i e = 1) (i : Fin n) (e : Fin (n+n)) :
    ∀ j f, pivot D i e j f ≠ 0 → j = (untag f).1 ∧ pivot D i e j f = 1 := by
  intro j f
  by_cases ht : D i e = 0
  · by_cases he : j = i
    · simp [pivot,he,ht]
    · simpa [pivot,he,ht] using hu j f
  · obtain ⟨hi,h1⟩ := hu _ _ ht
    by_cases he : j = i
    · subst j; simpa [pivot,h1] using hu i f
    · have hh : D j e = 0 := by
        by_contra h; exact he ((hu _ _ h).1.trans hi.symm)
      simpa [pivot,he,hh] using hu j f

theorem Kept.after (hz : Kept L T p o F z) (hl : 0 < L) (i j : Fin n) (e : Fin (n+n))
    (v : Option (Fin n)) : Kept L T p o F (pushArc T z i j e v) := by
  obtain ⟨ha,hb⟩ := spansNext hz.kept.honest.left hz.base hz.live i e
  refine ⟨hz.kept.after hl i j e v,ha,hb,hz.narrow.drop hl e,?_⟩
  dsimp only [pushArc,Thin.B]
  rw [show_next hz.kept.honest.right]
  exact unit_pivot hz.right j e

theorem Kept.undo (hz : Kept L T p o F z) (hl : 0 < L) (s : Stack n (n+n)) :
    Kept L T p o F (Sparse.undo T s z) := by
  induction s generalizing z with
  | nil => exact hz
  | cons g s ih => exact ih (hz.after hl g.1 g.2.1 g.2.2 _)

theorem Kept.carry (hz : Kept L T p o F z) {g : Ticket n (n+n)}
    (hl : 0 < L) (hg : Sparse.Fits L z.U d g) :
    Kept L T p o F (current (Sparse.carry T z d g)) := by
  rcases g with ((_ | u) | (u | (v | s)))
  · exact hz
  · exact hz
  · exact ⟨hz.kept.lowered_ok hg.1 _,hz.base,hz.live,hz.narrow,hz.right⟩
  · exact ⟨hz.kept.kill hg _,hz.base,hz.live,hz.narrow.drop hg _,hz.right⟩
  · exact hz.undo hl _

theorem Kept.partition_eq (hz : Kept L T p o F z)
    (hv : Valid D (partition K n) z.pair) : z.pair.2.1 = partition K n := by
  funext i e
  have hn : ¬∀ j, z.B.1.out j e = 0 := by
    intro he
    have ht := (hv.right Unit (fun _ => e) (fun _ => (1:K))).mpr
      (by intro j; change ∑ _ : Unit, (1:K)*z.B.1.out j e = 0; simp [he]) (untag e).1
    simp [partition] at ht
  obtain ⟨j,hj⟩ := not_forall.mp hn
  obtain ⟨rfl',h1⟩ := hz.right _ _ hj
  change z.B.1.out i e = if i = (untag e).1 then 1 else 0
  split
  · rename_i he; rw [← he] at rfl'; rwa [← rfl']
  · rename_i he; by_contra hh; exact he (hz.right _ _ hh).1

theorem Kept.mate (hz : Kept L T p o F z)
    (hv : Valid D (partition K n) z.pair) (i : Fin n) :
    Sparse.mate z.names i = (z.names.1 i).map (fun e => (untag e).1) := by
  change (z.pair.1.2 i).bind (locate z.pair.2.2) = (z.pair.1.2 i).map _
  cases hx : z.pair.1.2 i with
  | none => rfl
  | some e =>
    obtain ⟨j,hj⟩ := hv.mate hx
    have hh := hv.bb j e hj j
    rw [hz.partition_eq hv,partition,ite_eq_left rfl] at hh
    have he : j = (untag e).1 := by by_contra hn; simp [hn] at hh
    simp [locate_ok hv.bb hj,he]

end WLMI.Spine
end
