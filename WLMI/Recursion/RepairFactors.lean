import WLMI.Distances.ThreeSearch
import WLMI.Distances.PortalCode
import WLMI.Blocking.ClassMark

/-! # Real distance estimates from the three-port search -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Recover
open Function Finset Three
variable {K : Type} [Field K] {n d h k N l : ℕ}
  {g : Damp.Graph n} {s : Wt n} {B : ℝ} {D : Dists n} {m : Net K n d}
  {i j : Fin n} {t u : Key}

def Candidate (g : Damp.Graph n) (s : Wt n) (D : Dists n) (j : Fin n) (p : ℝ) :=
  s j ≤ p ∨ ∃ i t w, D i = some t ∧ g i j = some w ∧ real t+w ≤ p

structure Implements (m : Net K n d) (g : Damp.Graph n) (s : Wt n) : Prop where
  never : ∀ j, m.2.2.2 j = false
  bound : ∀ {D j t}, Reach m D j t → Candidate g s D j (real t)
  upper : ∀ {D j p}, D j = none → Candidate g s D j p → ∃ t, Reach m D j t ∧ real t ≤ p

def paid (D : Dists n) : ℕ := n-remain D

structure Labels (g : Damp.Graph n) (s : Wt n) (B : ℝ) (D : Dists n) : Prop where
  top : ∀ i t, D i = some t → real t ≤ s i
  base : ∀ i t, D i = some t → s i - paid D*B ≤ real t
  settled : ∀ i t, D i = some t → ∀ j u, D j = some u → ∀ w, g i j = some w → real u ≤ real t+w
  early : ∀ i t, D i = some t → ∀ j, D j = none → ∀ p, Candidate g s D j p → real t ≤ p

theorem increase (hj : D j = none) :
    paid (settle D j t) = paid D + 1 := by
  have h := less hj t
  have hc : remain D ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  unfold paid; omega

theorem inherit_set (hi : settle D j t i = some u) :
    i = j ∧ u = t ∨ D i = some u := by
  by_cases hx : i=j
  · subst i
    exact .inl ⟨rfl,Option.some.inj (by simpa [settle] using hi.symm)⟩
  · exact .inr (by simpa [settle,hx] using hi)

theorem advance (hf : Damp.Fits g s B) (h : Labels g s B D) (hj : D j = none)
    (ht : Candidate g s D j (real t))
    (hm : ∀ i, D i = none → ∀ p, Candidate g s D i p → real t ≤ p) :
    Labels g s B (settle D j t) := by
  have ha : real t ≤ s j := hm j hj _ (.inl le_rfl)
  have up (i u) (hi : D i = some u) : real u ≤ real t := h.early i u hi j hj _ ht
  have hb : s j - paid (settle D j t)*B ≤ real t := by
    rw [increase hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rcases ht with ht|⟨i,u,w,hi,hw,hu⟩
    · linarith [hf.nonneg,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (paid D)) hf.nonneg]
    · linarith [h.base i u hi,hf.min _ _ _ hw]
  refine ⟨?_,?_,?_,?_⟩
  · intro i u hi
    rcases inherit_set hi with ⟨rfl,rfl⟩|h'
    · exact ha
    · exact h.top _ _ h'
  · intro i u hi
    rcases inherit_set hi with ⟨rfl,rfl⟩|h'
    · exact hb
    · rw [increase hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      linarith [h.base _ _ h',hf.nonneg]
  · intro i u hi a v hv w hw
    have hn := hf.pos i a w hw
    rcases inherit_set hi with ⟨rfl,rfl⟩|hi'
    · rcases inherit_set hv with ⟨rfl,rfl⟩|hv
      · linarith
      · linarith [up _ _ hv]
    rcases inherit_set hv with ⟨rfl,rfl⟩|hv
    · exact hm a hj _ (.inr ⟨_,_,_,hi',hw,le_rfl⟩)
    · exact h.settled _ _ hi' _ _ hv _ hw
  · intro i u hi a hx p hp
    have hn : a ≠ j := by rintro rfl; simp [settle] at hx
    have hg : D a = none := by simpa [settle,hn] using hx
    have hl : real u ≤ real t := by
      rcases inherit_set hi with ⟨rfl,rfl⟩|hi
      · exact le_rfl
      · exact up _ _ hi
    apply hl.trans
    rcases hp with hp|⟨b,v,w,hv,hw,hb⟩
    · exact hm a hg p (.inl hp)
    rcases inherit_set hv with ⟨rfl,rfl⟩|hv
    · linarith [hf.pos _ _ _ hw]
    · exact hm a hg p (.inr ⟨_,_,_,hv,hw,hb⟩)

def values (D : Dists n) : Wt n := fun i => real ((D i).getD 0)

theorem laws (hf : Damp.Fits g s B) (hh : Implements m g s) :
    Laws m (Labels g s B) (fun z => Damp.Done g s B (values z.1)) := by
  refine ⟨⟨by simp [blank],by simp [blank],by simp [blank],by simp [blank]⟩,?_,?_,?_⟩
  · intro D h hn
    have all (i : Fin n) : ∃ t, D i = some t := by
      cases he : D i with
      | some t => exact ⟨_,rfl⟩
      | none =>
        obtain ⟨t,ht,_⟩ := hh.upper he (p:=s i) (.inl le_rfl)
        exact (hn _ _ ht).elim
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨t,ht⟩ := all i
      simpa only [values,ht,Option.getD_some] using h.top _ _ ht
    · intro i
      obtain ⟨t,ht⟩ := all i
      have hr : (paid D:ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n (remain D))
      simp only [values,ht,Option.getD_some]
      linarith [h.base _ _ ht,mul_le_mul_of_nonneg_right hr hf.nonneg]
    · intro i j w hw
      obtain ⟨u,hu⟩ := all i
      obtain ⟨v,hv⟩ := all j
      simpa only [values,hu,hv,Option.getD_some] using h.settled _ _ hu _ _ hv _ hw
  · intro D j t _ _ h
    rw [hh.never] at h; contradiction
  · intro D j t h ht _
    apply advance hf h ht.1.fresh (hh.bound ht.1)
    intro i hi p hp
    obtain ⟨u,hu,hg⟩ := hh.upper hi hp
    exact (real_mono (ht.2 _ _ hu)).trans hg

end WLMI.Recover
end

/-! # Realizing the two types of length with dot products -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Recover
open Function Finset Three Near Conga Half
variable {K : Type} [Field K] {n d h k N l : ℕ}
  {g : Damp.Graph n} {s : Wt n} {B : ℝ} {D : Dists n} {m : Net K n d}
  {i j : Fin n} {t u : Key}

abbrev V (K : Type) (d : ℕ) := Fin d → K
abbrev plane (d : ℕ) := d+d+1

def prime (x : V K d) (u : K) : V K (plane d) :=
  join (join x (u • x)) 0
def plain (y : V K d) : V K (plane d) :=
  join (join y 0) 0
def cross (y : V K d) (v : K) : V K (plane d) :=
  join (join ((-v) • y) y) 0
def origin (K : Type) [Field K] (d : ℕ) : V K (plane d) :=
  join 0 (fun _ : Fin 1 => 1)

@[simp] theorem origin_plain (y : V K d) : origin K d ⬝ᵥ plain y = 0 := by
  simp [origin,plain,join_dot]
@[simp] theorem origin_cross (y : V K d) (v : K) : origin K d ⬝ᵥ cross y v = 0 := by
  simp [origin,cross,join_dot]
@[simp] theorem origin_self : origin K d ⬝ᵥ origin K d = 1 := by
  rw [origin,join_dot]
  simp [dotProduct]
@[simp] theorem prime_origin (x : V K d) (u : K) : prime x u ⬝ᵥ origin K d = 0 := by
  simp [prime,origin,join_dot]
@[simp] theorem prime_plain (x y : V K d) (u : K) : prime x u ⬝ᵥ plain y = x ⬝ᵥ y := by
  simp [prime,plain,join_dot]
@[simp] theorem prime_cross (x y : V K d) (u v : K) :
    prime x u ⬝ᵥ cross y v = (u-v)*(x ⬝ᵥ y) := by
  simp [prime,cross,join_dot,smul_dotProduct,dotProduct_smul]; ring

abbrev Data (K : Type) (n d : ℕ) :=
  Half.Part K n n d × (Wt n × Wt n × Wt n) × (V K n × V K n) × ℝ × ℝ
namespace Data
variable [DecidableEq K]
variable (v : Data K n d)

def edge (i j : Fin n) :=
  v.2.1.1 i - v.2.1.2.1 j - if v.2.2.1.1 i = v.2.2.1.2 j then -v.2.2.2.1 else v.2.2.2.2

def graph : Damp.Graph n := by
  classical
  exact fun i j => if v.1.1 i ⬝ᵥ v.1.2 j ≠ 0 then some (edge v i j) else none

def make : Net K n (plane d) :=
  (join (join
    (fun j => (price (-v.2.1.2.1 j + v.2.2.2.1),plain (v.1.2 j)))
    (fun j => (price (-v.2.1.2.1 j - v.2.2.2.2),cross (v.1.2 j) (v.2.2.1.2 j))))
    (fun j => (price (v.2.1.2.2 j),origin K d)),
  fun _ => (0,origin K d),
  fun i => (price (v.2.1.1 i),prime (v.1.1 i) (v.2.2.1.1 i)),
  fun _ => false)

theorem fresh_offer (hj : D j = none) :
    Reach v.make D j (price (v.2.1.2.2 j)) := by
  refine ⟨Three.root v.make j,Three.right j,.inl ⟨_,rfl⟩,parent_right _,hj,?_,?_⟩ <;>
    simp [Three.root,make,Three.right,cost]

theorem along (hj : D j = none) (hi : D i = some t) (hw : v.graph i j = some B) :
    ∃ u, Reach v.make D j u ∧ real u ≤ real t+B := by
  unfold graph at hw
  split at hw
  case isFalse => contradiction
  rename_i hn
  obtain rfl := Option.some.inj hw
  by_cases h : v.2.2.1.1 i = v.2.2.1.2 j
  · refine ⟨cost v.make.1 (Three.offer v.make i t) (Three.left j),
      ⟨_,_,.inr ⟨i,t,hi,rfl⟩,parent_left _,hj,?_,rfl⟩,?_⟩
    · simpa [Three.offer,make,Three.left] using hn
    · simp only [Three.offer,make,Three.left,cost,joinL,edge,h,ite_true,real_add,real_price]; linarith
  · refine ⟨cost v.make.1 (Three.offer v.make i t) (Three.mid j),
      ⟨_,_,.inr ⟨i,t,hi,rfl⟩,parent_mid _,hj,?_,rfl⟩,?_⟩
    · simpa only [Three.offer,make,Three.mid,joinL,joinR,prime_cross] using mul_ne_zero (sub_ne_zero.mpr h) hn
    · simp only [Three.offer,make,Three.mid,cost,joinR,joinL,edge,h,ite_false,real_add,real_price]; linarith

end Data

namespace Data
variable [DecidableEq K] (v : Data K n d)

theorem rises (he : 0 ≤ v.2.2.2.1) (hm : 0 ≤ v.2.2.2.2) (ht : Reach v.make D j t) :
    Candidate v.graph v.2.1.2.2 D j (real t) := by
  obtain ⟨x,e,hx,hj,_,hn,rfl⟩ := ht
  have hp := ports e
  rw [hj] at hp
  rcases hx with ⟨i,rfl⟩|⟨i,s,hi,rfl⟩
  · rcases hp with rfl|rfl|rfl
    · simp only [Three.root,make,Three.left,joinL,origin_plain,ne_eq,not_true_eq_false] at hn
    · simp only [Three.root,make,Three.mid,joinL,joinR,origin_cross,ne_eq,not_true_eq_false] at hn
    · left; simp only [Three.root,make,Three.right,cost,joinR,zero_add,real_price,le_refl]
  right
  refine ⟨i,s,v.edge i j,hi,?_⟩
  rcases hp with rfl|rfl|rfl
  · simp only [Three.offer,make,Three.left,joinL,prime_plain] at hn
    refine ⟨by simp [graph,hn],?_⟩
    simp only [Three.offer,make,Three.left,joinL,edge,cost,real_add,real_price]
    split <;> linarith
  · simp only [Three.offer,make,Three.mid,joinL,joinR,prime_cross] at hn
    have ho := right_ne_zero_of_mul hn
    have hf := sub_ne_zero.mp (left_ne_zero_of_mul hn)
    refine ⟨by simp [graph,ho],?_⟩
    simp only [Three.offer,make,Three.mid,joinL,joinR,edge,hf,ite_false,cost,real_add,real_price]
    linarith
  · simp only [Three.offer,make,Three.right,joinR,prime_origin,ne_eq,not_true_eq_false] at hn

theorem works (he : 0 ≤ v.2.2.2.1) (hm : 0 ≤ v.2.2.2.2) :
    Implements v.make v.graph v.2.1.2.2 := by
  refine ⟨fun j => rfl, fun h => v.rises he hm h,?_⟩
  intro D j p hj hp
  rcases hp with hp|⟨i,t,w,hi,hw,h⟩
  · exact ⟨_,v.fresh_offer hj,hp⟩
  obtain ⟨u,hu,hl⟩ := v.along hj hi hw
  exact ⟨u,hu,hl.trans h⟩
end Data

end WLMI.Recover
end

/-! # Building and running the implicit graph for reverse substitution -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Recover
open Function Finset Three
variable {K : Type} [Field K] {n d h k N l : ℕ}
  {g : Damp.Graph n} {s : Wt n} {B : ℝ} {D : Dists n} {m : Net K n d}
  {i j : Fin n} {t u : Key}

open Model Model.Build LV
variable [DecidableEq K] {a b u0 r : ℕ}

def primeCode : Build K (fun z : V K d × K => prime z.1 z.2) (500*(d+1)) := by
  apply Build.limit
  · unfold prime
    apply Half.combine
    · apply Half.combine (atom .fst)
      apply table; simp only [Pi.smul_apply,smul_eq_mul]; chrom
    · exact Half.zeros
  · ring_nf; omega

def plainCode : Build K (@plain K _ d) (500*(d+1)) := by
  apply Build.limit
  · exact Half.combine (Half.combine (atom .copy) Half.zeros) Half.zeros
  · ring_nf; omega

def crossCode : Build K (fun z : V K d × K => cross z.1 z.2) (500*(d+1)) := by
  apply Build.limit
  · unfold cross
    apply Half.combine
    · apply Half.combine
      · apply table; simp only [Pi.smul_apply,smul_eq_mul,← zero_sub]; chrom
      · exact atom .fst
    · exact Half.zeros
  · ring_nf; omega

def originCode {X : Type} : Build K (fun _ : X => origin K d) (500*(d+1)) := by
  apply Build.limit
  · exact Half.combine Half.zeros (table (atom .kone))
  · ring_nf; omega

def build : Build K (@Data.make K _ n d) (20000*(n+1)*(d+1)) := by
  apply Build.limit
  · unfold Data.make
    apply pair
    · apply Half.combine
      · apply Half.combine
        · apply table; apply pair
          · chrom
          · apply Build.seq (q:=plainCode)
            chrom
        · apply table; apply pair
          · chrom
          · exact (pair (Build.read (atom .fst).proj₁.proj₂ (atom .snd))
              (Build.read (atom .fst).proj₂.proj₂.proj₁.proj₂ (atom .snd))).seq crossCode
      · apply table; apply pair _ originCode; chrom
    · apply pair
      · exact table (pair key0 originCode)
      · apply pair
        · apply table; apply pair
          · chrom
          · exact (pair (Build.read (atom .fst).proj₁.proj₁ (atom .snd))
              (Build.read (atom .fst).proj₂.proj₂.proj₁.proj₁ (atom .snd))).seq primeCode
        · exact table (atom .no)
  · ring_nf; omega

def fetch (w : Option (Result n)) : Wt n :=
  match w with
  | none => fun _ => 0
  | Option.some z => values z.1

def fetchCode : Build K (@fetch n) (100*(n+1)) := by
  apply Build.limit
  · unfold fetch
    refine' (casesO (K:=K) (p:=fun z : Option (Result n) => z) (f:=fun _ (_ : Fin n) => (0:ℝ)) (g:=fun _ z => values z.1)
      (atom .copy) (table (f:=fun (_ : Option (Result n)) (_ : Fin n) => (0:ℝ)) (atom .zero)) _).equal _
    rotate_left 1
    · apply table; unfold values
      exact realPart (getD (Build.read (atom .fst).proj₂.proj₁ (atom .snd)) key0)
    · intro x; cases x <;> rfl
  · norm_num; omega

variable (G : Gear n N h k)
def distances (d l : ℕ) : Jet K (Data K n d) (Wt n) :=
  ((seek G K (plane d) l).input build).applyB fetchCode

def time (n d h l k : ℕ) := 20000*(n+1)*(d+1)+bill n (plane d) h l k+3+100*(n+1)

theorem distances_ok {v : Data K n d} (he : 0 ≤ v.2.2.2.1) (hm : 0 ≤ v.2.2.2.2)
    (hf : Damp.Fits v.graph v.2.1.2.2 B) :
    (distances G d l).Gives l v (risk n N) (time n d h l k)
      (Damp.Done v.graph v.2.1.2.2 B) := by
  have hs := seek_ok (l:=l) G (laws hf (v.works he hm))
  apply Jet.Gives.applyB fetchCode (Jet.Gives.input build (x:=v) hs)
  rintro _ ⟨y,rfl,hy⟩
  exact hy

end WLMI.Recover
end

/-! # Alternate columns in coordinates of the selected transversal -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Recover
open Function Finset Model Model.Build LV WLMI.Flag WLMI.Skin
variable {K : Type} [Field K] [DecidableEq K] {n d h k N l t r J : ℕ}
  {A : Pack K n r} {a : Colors n} {C : Skin.Board K n r}

def fields (C : Skin.Board K n r) : Half.Part K n n (r+r) :=
  (fun i => Half.join (C.X i) (C.Z i),
   fun j => Half.join (fun k => (if C.active j then -C.beta j else 1)*C.Y k j)
     (fun k => Wood.map C.slots C.active k j))

theorem fields_ok (hf : Wood.Lists C.slots C.active) (i j : Fin n) :
    (fields C).1 i ⬝ᵥ (fields C).2 j = C.showA i (alt C.active j) := by
  unfold fields
  rw [Half.join_dot]
  have he (s : K) : C.X i ⬝ᵥ (fun u => s*C.Y u j) = s*C.crimson i j := by
    simp only [dotProduct,Board.crimson, Matrix.mul_apply,mul_sum]
    apply sum_congr rfl; intro _ _; ring
  rw [he]
  change _ + (C.Z * Wood.map (K:=K) C.slots C.active : Gauss.Sq K n) i j = _
  cases hj : C.active j
  · rw [Wood.map_false _ hj]
    simp [Board.showA,alt,hj]
  · obtain ⟨k,hk,hj'⟩ := Wood.locate_ok C.slots (hf j hj)
    rw [Wood.map_true _ hk hj]
    simp [Board.showA,alt,hj,Board.edge_on (C:=C) hk hj' hj]; ring

theorem anchor_zero (A : Pack K n r) (a : Colors n) :
    anchor A a 0 = Flag.cols (view A) (pick a) := by
  ext i j
  cases hj : a j <;> simp [anchor,Flag.cols,pick,hj]

def factors (hn : 0 < n) (A : Pack K n r) (a : Colors n) :=
  fields (setup A a 0 (Normalize.pack ⟨0,hn⟩ r id a))

theorem factors_ok (hn : 0 < n) (ha : law (view A) (pick a)) (i j : Fin n) :
    (factors hn A a).1 i ⬝ᵥ (factors hn A a).2 j =
      chart (view A) (pick a) i (alt a j) := by
  have hu : (anchor A a 0).det ≠ 0 := by rw [anchor_zero]; exact ha
  have hf := Wood.enough ⟨0,hn⟩ (anchor_small hu)
  unfold factors
  rw [fields_ok (C:=setup A a 0 (Normalize.pack ⟨0,hn⟩ r id a)) hf, setup_ok hf hu, anchor_zero]
  rfl

def fieldsCode : Build K (@fields K _ n r) (4000*(n+1)*(r+1)) := by
  apply Build.limit
  · apply Build.share (f:=fun C : Skin.Board K n r => Wood.map (K:=K) C.slots C.active)
      (g:=fun C M => ((fun i => Half.join (C.X i) (C.Z i)),
        fun j => Half.join (fun k => (if C.active j then -C.beta j else 1)*C.Y k j)
          (fun k => M k j)))
    · exact (pair (atom .snd).proj₂.proj₂.proj₁ (atom .snd).proj₂.proj₂.proj₂.proj₁).seq Wood.mapCode
    · apply pair
      · apply table; apply Half.combine
        · unfold Board.X; chrom
        · unfold Board.Z; chrom
      · apply table; apply Half.combine
        · apply table
          simp only [Board.active,Board.beta,Board.Y,← zero_sub]
          apply kmul
          · apply branch
            · chrom
            · chrom
            · exact atom .kone
          · chrom
        · apply table; chrom
  · norm_num; ring_nf; omega

def factorsCode (T : Skin.Kit K n r t) (hn : 0 < n) : Build K
    (fun z : Pack K n r × Colors n => factors hn z.1 z.2) (10000*t) := by
  apply Build.limit
  · exact ((pair (atom .fst) (pair (atom .snd) (pair Half.zeros
      ((pair (table (f:=fun _ => id) (atom .snd)) (atom .snd)).seq
        (Normalize.packCode ⟨0,hn⟩))))).seq (setupCode T)).seq fieldsCode
  · have h := T.base; ring_nf at h ⊢; omega

end WLMI.Recover
end
