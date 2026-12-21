import WLMI.Scaling.Seats

/-! # Two full bases differ in at most twice the width many labels -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Copanel
open Matrix Finset Function WLMI.Flag Gauss Skin
variable {K : Type} [Field K] {n r : ℕ} {A : Pack K n r}
  {s t : Finset (Fin (n+n))}

def reds (s : Finset (Fin (n+n))) := s.filter fun j => (untag j).2 = true

theorem red_le (hs : Indep (front (view A)) s) : #(reds s) ≤ r := by
  let b : Tab K r (n+n) := fun i j => A.2.1 i (untag j).1
  have h : Indep b (reds s) := by
    apply Indep.test.mpr
    intro c hc
    let f : reds s → s := fun i => ⟨i.val,(mem_filter.mp i.property).1⟩
    have hi : Injective f := fun _ _ he => Subtype.ext (congrArg (fun t : s => t.val) he)
    apply Fintype.linearIndependent_iff.mp (hs.comp f hi) c
    funext i
    have he (j : reds s) : (untag (f j).val).2 = true := (mem_filter.mp j.property).2
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,front,view,
      Matrix.of_apply,he,ite_true,Skin.red,Pi.zero_apply,Matrix.mul_apply,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    rw [← mul_zero (A.1 i k),← hc k,mul_sum]
    apply sum_congr rfl
    intro j _
    exact mul_left_comm _ _ _
  exact h.card_le

theorem all_red (s : Finset (Fin (n+n))) : #s ≤ n + #(reds s) := by
  let B := s.filter fun j => ¬(untag j).2 = true
  have hi : Injective (fun j : B => (untag j.val).1) := by
    intro i j he
    have hi : (untag i.val).2 = false := Bool.eq_false_iff.mpr (mem_filter.mp i.property).2
    have hj : (untag j.val).2 = false := Bool.eq_false_iff.mpr (mem_filter.mp j.property).2
    exact Subtype.ext (by simpa using congrArg tag (Prod.ext he (hi.trans hj.symm) : untag i.val = untag j.val))
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,Fintype.card_fin] at hc
  unfold B at hc
  unfold reds
  have he := card_filter_add_card_filter_not (s:=s) (fun j => (untag j).2 = true)
  omega

theorem difference (hs : Indep (front (view A)) s) (ht : Indep (front (view A)) t) :
    #(s \ t) ≤ 2*r+(n-#t) := by
  have hu := all_red (s ∪ t)
  rw [show reds (s ∪ t) = reds s ∪ reds t from filter_union ..] at hu
  have h := (card_union_le (reds s) (reds t)).trans (Nat.add_le_add (red_le hs) (red_le ht))
  have he := card_union_add_card_inter s t
  have hc := card_sdiff_add_card_inter s t
  omega

theorem partition_sum (K : Type) [Field K] (hs : Indep (partition K n) s)
    (hc : #s = n) (y : Wt n) :
    wt (fun e => y (untag e).1) s = Layer.score y := by
  obtain ⟨f,hf,hh⟩ := hs.support
  let σ : s ≃ Fin n := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by simp [hc]⟩)
  have he (i : s) : (untag i.val).1 = σ i := by
    by_contra hn
    exact hh i (ite_eq_right (Ne.symm hn))
  rw [wt,← sum_attach s (fun e => y (untag e).1),← univ_eq_attach,
    Layer.score,← Equiv.sum_comp σ y]
  simp only [he]

end WLMI.Copanel
end

/-! # The ordered, nearly full initial state of one paired digit -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Copanel
open Finset Function WLMI.Flag Gauss Skin Layer
variable {K : Type} [Field K] {n r : ℕ} {f : Fin r → Fin (n+r)} {g : Fin n → Fin (n+r)}
  {N : Mat K r (n+r)} {A : Pack K n r} {M : Sq K r}
  {w : Wt r} {z u : Wt (n+n)} {s : Finset (Fin (n+n))} {y : Wt n}

def net (u : Wt (n+n)) (y : Wt n) : Wt (n+n) := fun e => u e - y (untag e).1

theorem net_grid (hu : Grid u) (hy : Grid y) : Grid (net u y) :=
  fun e => (hu e).sub (hy (untag e).1)

def zeroed (n : ℕ) : Order n (n+n) := (fun _ => 1,fun _ => 1,fun _ => 0)
def pair (Y : Mat K r n) (N : Mat K r (n+r)) (f : Fin r → Fin (n+r)) (g : Fin n → Fin (n+r)) :
    Pair K n (n+n) :=
  ((table Y N f g,west g),(partition K n,east f))

def warm (Y : Mat K r n) (N : Mat K r (n+r)) (f : Fin r → Fin (n+r)) (g : Fin n → Fin (n+r))
    (x y : Wt n) (z : Wt (n+n)) : Config K n (n+n) := ((pair Y N f g,(x,y),zeroed n),z)

theorem right (u : Wt (n+n)) (y : Wt n) {i e} (h : partition K n i e ≠ 0) :
    u e - net u y e = y i := by
  have he : i = (untag e).1 := by by_contra hn; exact h (ite_eq_right hn)
  unfold net; rw [he]; ring

theorem Fit.valid (h : Fit A z M w N f g) :
    Valid (front (view A)) (partition K n) (pair (D A M) N f g) :=
  ⟨h.rep,fun _ _ _ _ => Iff.rfl,h.comp.west_basic _ _,east_basic _,h.comp.same⟩

theorem Fit.few (h : Fit A z M w N f g) : defect (pair (D A M) N f g) ≤ r := by
  change n - #(picked (west g)) ≤ r
  rw [h.comp.same]; exact east_few _

theorem Fit.score (h : Fit A z M w N f g) (hs : Indep (front (view A)) s) (hc : #s = n) :
    ∃ t : Finset (Fin (n+n)), Indep (front (view A)) t ∧ #t = n ∧
      Layer.score (scores z w g) = wt z t ∧ (Grid z → Grid (scores z w g)) := by
  obtain ⟨b,hb,he⟩ := h.real_basis hs hc
  refine ⟨_,(h.rep.same _).mpr hb.indep,(Offer.full_iff hb).mp (fun i => by simp),?_,?_⟩
  · unfold wt
    rw [← hb.total,Layer.score,total,sumRange_eq]
    simp [he]
  · intro hg i; rw [he]; exact hg _

variable (h : Fit A (net u y) M w N f g)
include h

theorem Fit.guide :
    Majorant (table (D A M) N f g) (partition K n) u (scores (net u y) w g) y (net u y) :=
  ⟨h.major,fun _ _ he => (right u y he).le⟩

theorem Fit.good :
    Layer.Good (pair (D A M) N f g) (scores (net u y) w g) y (fun _ => 1)
      (fun _ => 1) (fun _ => 0) (net u y) (dualR u (net u y)) (Layer.top n (n+n)) := by
  refine ⟨fun he => h.major _ _ he,?_,fun _ => by decide,?_,fun _ => by decide,
    fun _ => by unfold Layer.top; omega,?_⟩
  · intro j e he
    unfold dualR
    linarith [right u y (i:=j) (e:=e) (K:=K) he]
  · intro j e he
    have ht : y j = u e-net u y e-1 := he.2
    linarith [right u y (i:=j) (e:=e) (K:=K) he.1]
  · intro i j e he
    have hj : partition K n j e ≠ 0 := by
      have ht := h.valid.bb _ _ he.2 j
      change partition K n j e = _ at ht
      rw [ht,ite_eq_left rfl]; exact one_ne_zero
    refine ⟨h.seatprice he.1,?_,rfl,rfl⟩
    unfold dualR; linarith [right u y hj]

theorem Fit.ordered (hu : Grid u) (hy : Grid y) (hx : Grid (scores (net u y) w g)) :
    Ordered (front (view A)) (partition K n) u
      (warm (D A M) N f g (scores (net u y) w g) y (net u y)) := by
  refine ⟨⟨h.valid,h.good,?_⟩,hx,hy,net_grid hu hy⟩
  change Blocked (pair (D A M) N f g) (weight (net u y) (dualR u (net u y)))
    (scores (net u y) w g) y
  rw [dualR_weight]
  refine ⟨fun _ => True,fun _ => False,fun _ _ => trivial,fun _ _ => id,fun _ _ _ _ _ => trivial,?_⟩
  intro i j e ha he _
  linarith [h.guide.left i e ha.1,h.guide.right j e ha.2]

end WLMI.Copanel
end

/-!
# A digit budget governed by the width, independent of the number of pairs

The reference basis is only used in proofs. The next call receives the
prices and the new weight vector, without an optimality oracle.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Copanel
open Finset Function WLMI.Flag Gauss Skin Layer
variable {K : Type} [Field K] {n r k : ℕ} {f : Fin r → Fin (n+r)} {g : Fin n → Fin (n+r)}
  {N : Mat K r (n+r)} {A : Pack K n r} {M : Sq K r}
  {w : Wt r} {z u : Wt (n+n)} {s : Finset (Fin (n+n))} {y : Wt n}

structure Mild (A : Pack K n r) (u : Wt (n+n)) (y : Wt n) (s : Finset (Fin (n+n))) : Prop where
  grid : Grid y
  basis : Common (front (view A)) (partition K n) s
  full : #s = n
  slack : ∀ t, Indep (front (view A)) t → #t = n →
    wt (net u y) t ≤ wt (net u y) s + #(t \ s)

theorem Mild.start (hs : Basis (front (view A)) (partition K n) s) : Mild A 0 0 s := by
  obtain ⟨hb,hc⟩ := basis_iff.mp hs
  refine ⟨fun _ => whole_zero,hb,hc,?_⟩
  intro t _ _
  simp [wt,net]

theorem net_value (K : Type) [Field K] (hs : Indep (partition K n) s)
    (hc : #s = n) (u : Wt (n+n)) (y : Wt n) :
    wt (net u y) s = wt u s - Layer.score y := by
  rw [← partition_sum K hs hc]
  simp only [net,wt,sum_sub_distrib]

theorem change_sets {w z : Wt k} (h : Next w z) (s t : Finset (Fin k)) :
    wt z t - wt z s ≤ 2*(wt w t-wt w s)+#(t \ s)+#(s \ t) := by
  have eq (w : Wt k) (s t : Finset (Fin k)) :
      wt w s = wt w (s \ t)+wt w (s ∩ t) := by
    have he := sum_sdiff (inter_subset_left (s₁:=s) (s₂:=t)) (f:=w)
    rwa [show s \ (s ∩ t) = s \ t by ext; simp,eq_comm] at he
  have ha := h.sum (s \ t)
  have hb : wt z (t \ s) ≤ wt w (t \ s)+wt w (t \ s)+#(t \ s) := by
    simpa [wt,sum_add_distrib] using sum_le_sum (s:=t \ s) (fun i _ => h.hi i)
  rw [eq z t s,eq z s t,eq w t s,eq w s t,inter_comm s t]
  linarith

theorem Mild.energy (h : Mild A u y s) (hz : Next u z) (t : Finset (Fin (n+n)))
    (ht : Indep (front (view A)) t) (hc : #t = n) :
    wt (net z (double y)) t + Layer.score (double y) - wt z s ≤ 8*(r:ℝ) := by
  have hh : Next (net u y) (net z (double y)) := by
    refine ⟨net_grid hz.integral (fun i => (h.grid i).add (h.grid i)),?_,?_⟩
    · intro e; unfold net Layer.double; linarith [hz.lo e]
    · intro e; unfold net Layer.double; linarith [hz.hi e]
  have he := change_sets hh s t
  rw [net_value K h.basis.2 h.full] at he
  have h₁ := difference ht h.basis.1
  have h₂ := difference h.basis.1 ht
  rw [h.full,Nat.sub_self,add_zero] at h₁
  rw [hc,Nat.sub_self,add_zero] at h₂
  have h₃ : (#(t \ s) : ℝ) ≤ 2*r := by exact_mod_cast h₁
  have h₄ : (#(s \ t) : ℝ) ≤ 2*r := by exact_mod_cast h₂
  linarith [h.slack t ht hc]

def begin (A : Pack K n r) (M : Sq K r) (w : Wt r) (N : Mat K r (n+r))
    (f : Fin r → Fin (n+r)) (g : Fin n → Fin (n+r)) (u : Wt (n+n)) (y : Wt n) :=
  warm (D A M) N f g (scores (net u y) w g) y (net u y)

theorem budget (h : Mild A u y s) (hz : Next u z)
    (hf : Fit A (net z (double y)) M w N f g) :
    Budget (front (view A)) (partition K n) z (net z (double y))
      (begin A M w N f g z (double y)) s (11*r) := by
  obtain ⟨t,ht,hc,he,hg⟩ := hf.score h.basis.1 h.full
  have hy : Grid (double y) := fun i => (h.grid i).add (h.grid i)
  refine ⟨hf.ordered hz.integral hy (hg (net_grid hz.integral hy)),hz.integral,
    h.basis,h.full,hf.guide,?_⟩
  intro v hv hk
  have hi := difference h.basis.1 hv.1
  have hm : n-#v ≤ r := hk.trans hf.few
  have hh : (#(s \ v):ℝ) ≤ 3*r := by exact_mod_cast (show #(s \ v) ≤ 3*r by omega)
  change Layer.score (scores (net z (double y)) w g) + Layer.score (double y) - wt z s + _ ≤ _
  rw [he]
  push_cast
  linarith [h.energy hz t ht hc]

end WLMI.Copanel
end

/-! # Passing the group prices to the next digit -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Copanel
open Finset Function WLMI.Flag Skin Layer
variable {K : Type} [Field K] {n r : ℕ} {A : Pack K n r}
  {u : Wt (n+n)} {v : Config K n (n+n)}

def groupPrice (v : Config K n (n+n)) : Wt n := v.Y ∘ site v.tab.2.2

theorem packed (h : Ordered (front (view A)) (partition K n) u v)
    (he : defect v.tab = 0) : Packed (view A) v.tab :=
  ⟨h.closed.valid,(basis_iff.mp (h.opt he).1).2⟩

theorem group_sum (h : Packed (view A) v.tab) :
    Layer.score (groupPrice v) = Layer.score v.Y :=
  Equiv.sum_comp (Equiv.ofBijective _ h.bij) v.Y

theorem mild_again (h : Ordered (front (view A)) (partition K n) u v)
    (he : defect v.tab = 0) : Mild A u (groupPrice v) (picked v.tab.1.2) := by
  let S := picked v.tab.1.2
  have hp := packed h he
  have hc := h.closed.valid.common
  refine ⟨fun i => h.gy _,hc,hp.full,?_⟩
  intro t ht hc'
  let p : Wt (n+n) := fun e => net u (groupPrice v) e - if e ∈ S then 0 else 1
  have hm : ∀ i e, v.tab.1.1 i e ≠ 0 → p e ≤ v.X i := by
    intro i e hi
    have hr : v.tab.2.1 (site v.tab.2.2 (untag e).1) e ≠ 0 := by
      simpa only [tag_read] using hp.target (untag e)
    let j := site v.tab.2.2 (untag e).1
    have ha : WLMI.Arc v.tab i j e := ⟨hi,hr⟩
    change u e - v.Y j - (if e ∈ S then 0 else 1) ≤ v.X i
    split
    · next hs =>
      obtain ⟨k,hk⟩ := mem_picked.mp hs
      obtain ⟨l,hl⟩ := hp.valid.mate hk
      have hik : i = k := by by_contra h; exact hi (by simp [hp.valid.ba _ _ hk,h])
      have hjl : j = l := by by_contra h; exact ha.2 (by simp [hp.valid.bb _ _ hl,h])
      rw [hik,hjl,h.feasible.tight (i:=k) (j:=l) (e:=e) ⟨hk,hl⟩]
      linarith
    · linarith [h.feasible.bound ha]
  have ha := full_bound ((hp.valid.left.same _).mp ht) hc' hm
  have hb : wt p t = wt (net u (groupPrice v)) t - #(t \ S) := by
    rw [wt,wt,show t \ S = t.filter fun i => i ∉ S by ext; simp,← sum_boole,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [p,hi]
  have hd := full_eq hp.valid h.feasible rfl he
  rw [hb] at ha
  rw [net_value K hc.2 hp.full,group_sum hp]
  unfold S at ha
  unfold value at hd
  linarith

open Model Model.Build
variable [DecidableEq K]

def name (b : Slots n) (j : Fin n) := ((b j).map untag).getD (j,false)
def groups (b : Slots n) : Fin n → Fin n := fun i => (name b i).1
def places (K : Type) [Field K] [DecidableEq K] (hn : 0 < n) (b : Slots n) :=
  Ordering.sort (Ordering.indices (K:=K)) hn (groups b)

theorem group_at {S : Pair K n (n+n)} (h : Packed (view A) S) (i : Fin n) :
    name S.2.2 (site S.2.2 i) = pick (Flag.decode S.2.2) i := by
  simp only [name,h.at_site,Option.map_some,Option.getD_some,read_tag]

theorem places_ok {S : Pair K n (n+n)} (h : Packed (view A) S) (hn : 0 < n) :
    places K hn S.2.2 = site S.2.2 := by
  have hg : LeftInverse (groups S.2.2) (site S.2.2) := fun i => congrArg Prod.fst (group_at h i)
  have hi := (hg.rightInverse_of_surjective h.bij.2).injective
  let q := places K hn S.2.2
  have hm : StrictMono (groups S.2.2 ∘ q) :=
    (Ordering.sorted (Ordering.indices (K:=K)) hn (groups S.2.2)).strictMono_of_injective
      (hi.comp (Ordering.bijective _ _ _).1)
  funext i
  apply hi
  rw [hg i]
  exact le_antisymm (hm.dual.id_le (OrderDual.toDual i)) (hm.id_le i)

def placesCode (hn : 0 < n) :
    Build K (places K hn) (2000*(n+1)*(Ordering.levels n+1)) := by
  apply Build.limit
  · apply Build.seq (q:=Ordering.sortCode Ordering.indices hn) (f:=@groups n)
    unfold groups name
    apply Model.Build.table; chrom
    apply mapO <;> chrom
  · norm_num; ring_nf; omega

end WLMI.Copanel
end
