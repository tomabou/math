import NR53.PortPair
import NR53.RampStart
import NR53.PortRenew

/-! Addresses of the remaining unit axes in an arbitrary root, without any assumption that old real parts are leaves. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}

section

structure Pins (f : Fin n → Prop) (m : Fin n → Fin n) (g : ↥S → Fin n)
    (d : Mem ℕ) : Prop where
  marked : ∀ i, f (g i)
  all : ∀ j, f j → ∃ i, g i = j
  inject : Function.Injective (fun i => m (g i))
  slot : ∀ i : ↥S, d i.val.val = (m (g i)).val

def axes (m : Fin n → Fin n) (g : ↥S → Fin n) (T : Selection r) :=
  (univ.filter (fun i : ↥S => i.val ∉ T)).image (fun i => m (g i))

theorem member {k : Fin n} :
    k ∈ axes m g T ↔ ∃ i : ↥S, i.val ∉ T ∧ m (g i) = k := by simp [axes]

namespace Pins
variable (b : Pins f m g d)
include b

theorem inj : Function.Injective g := fun _ _ e => b.inject (congrArg m e)

theorem mates (T : Selection r) : Mates f m (axes m g T) := by
  intro j u
  obtain ⟨i,_,rfl⟩ := member.mp u
  exact ⟨g i,b.marked i,rfl⟩

theorem owed_at {y : Drive F}
    (h : ∀ i : ↥S, evalAt n y.1.2 (m (g i)) - y.2.2.1 = -(2*L.price i.val)) (T : Selection r) :
    owed y (axes m g T) = 2*cost L.price (S \ T) := by
  let z := fun i : Fin r => if i ∉ T then -(2*L.price i) else 0
  have u : (∑ i : ↥S, z i.val) = ∑ i ∈ S, z i :=
    (sum_subtype S (fun _ => Iff.rfl) z).symm
  have t : S.filter (fun i => i ∉ T) = S \ T := by ext;simp
  unfold z at u
  rw [← sum_filter,← sum_filter,t] at u
  unfold owed axes
  rw [sum_image b.inject.injOn]
  simp only [h,u,sum_neg_distrib,← mul_sum,neg_neg,cost]

end Pins

theorem two_axes (q : S \ T = {i.val,j.val}) :
    axes m g T = {m (g i),m (g j)} := by
  have ht (u : ↥S) : u.val ∉ T ↔ u = i ∨ u = j := by
    rw [← show u.val ∈ S \ T ↔ u.val ∉ T by simp,q,mem_insert,mem_singleton]
    rw [Subtype.ext_iff,Subtype.ext_iff]
  ext u
  rw [member,mem_insert,mem_singleton]
  simp only [ht]
  grind

theorem partner (t : (S \ T).card = 2) (v : i.val ∈ S \ T) :
    ∃ j : ↥S, i ≠ j ∧ S \ T = {i.val,j.val} := by
  obtain ⟨a,b,e,y⟩ := card_eq_two.mp t
  have z : a ∈ S ∧ b ∈ S := by
    have q : ({a,b} : Selection r) ⊆ S := y ▸ sdiff_subset
    exact ⟨q (by simp),q (by simp)⟩
  rw [y,mem_insert,mem_singleton] at v
  rcases v with l|l
  · exact ⟨⟨b,z.2⟩,fun h => e (l.symm.trans (congrArg Subtype.val h)),by simp [y,l]⟩
  · exact ⟨⟨a,z.1⟩,fun h => e ((congrArg Subtype.val h).symm.trans l),by simp [y,l,pair_comm]⟩

end

/-! The invariant required of the real parts mentions all attainable costs and all prescribed singleton sets. It is independent of the current numerical prices. -/
section

def Meaning (R : Hubs D H) (P : H → FamilyOut F (Fin n)) (f : Fin n → Prop)
    (m : Fin n → Fin n) (g : ↥S → Fin n) (A : Mat F r p) (w : Fin p → ℤ)
    (J : Selection p) :=
  ∀ T, T ⊆ S → ∀ v, payable P (others R f) (matrixForm D.form) (axes m g T) v ↔
    ∃ K, Completed A K T ∧ v = 2*(cost w K - cost w J)

namespace Meaning
variable (a : Meaning R P f m g A w J) (l : Pins f m g d)
include a l

theorem attainable {y : Drive F}
    (z : ∀ i : ↥S, evalAt n y.1.2 (m (g i)) - y.2.2.1 = -(2*L.price i.val)) (h : T ⊆ S) :
    enables R y P f (axes m g T) ↔ ∃ K, Tight A w L J S K T := by
  rw [enables,l.owed_at z,a _ h]
  apply exists_congr
  intro K
  rw [show Tight A w L J S K T ↔
      Completed A K T ∧ slack w L J S K T = 0 from
    ⟨fun b => ⟨b.basis,b.exactCost⟩,fun ⟨b,c⟩ => ⟨b,h,c⟩⟩,slack_formula h]
  exact and_congr_right (fun _ => by omega)

theorem fee {u s : Fin n → ℤ} (v : Auxiliary R P f m u s)
    (z : ∀ i : ↥S, duty u m (g i) = -(2*L.price i.val)) (i : ↥S) (t : ℤ) :
    fees R P (axis F (g i)) t ↔ ∃ K T, Augment A J S K T ∧ i.val ∈ S \ T ∧
      t = 2*slack w L J S K T := by
  rw [v.tariff (l.marked i)]
  constructor
  · rintro ⟨j,q,b,c,e,rfl⟩
    obtain ⟨j,rfl⟩ := l.all j q
    have h : i.val ≠ j.val := fun y => b (congrArg g (Subtype.ext y))
    let T := S \ {i.val,j.val}
    have r : T ⊆ S := sdiff_subset
    have p : S \ T = {i.val,j.val} := by
      have u := i.property
      have d := j.property
      ext k; simp [T]
    rw [← two_axes (m:=m) (g:=g) p] at e
    obtain ⟨K,k,rfl⟩ := (a T r c).mp e
    refine ⟨K,T,⟨k,r,by rw [p];simp [h]⟩,by rw [p];simp,?_⟩
    rw [slack_formula r,p,z i,z j]
    simp [cost,h];ring
  · rintro ⟨K,T,q,e,rfl⟩
    obtain ⟨j,h,p⟩ := partner q.2.2 e
    have y : i.val ≠ j.val := fun z => h (Subtype.ext z)
    refine ⟨g j,l.marked j,fun b => h (l.inj b),2*(cost w K-cost w J),?_,?_⟩
    · rw [← two_axes (m:=m) (g:=g) p]
      exact (a T q.2.1 _).mpr ⟨K,q.1,rfl⟩
    · rw [slack_formula q.2.1,p,z i,z j]
      simp [cost,y];ring

end Meaning

end

/-! A stored state for the next change of dual prices. The quantified families and their interpretations are proofs only. The program sees prices, addresses, a root and stacks. -/
section
variable [DecidableEq F]

abbrev Depot (F : Type) := Ordinary.Key F × Mem (Pile F)

def start (z : Depot F) (t : ℕ) : Cabinet F := (Ordinary.preset z.1.1 t,z.2)

def trials (z : Depot F) (r M : ℕ) : Cabinet F :=
  (Ordinary.queryGates z.1.1 z.1.2 r M,z.2)

structure Chart (A : Mat F r p) (w : Fin p → ℤ) (J : Selection p)
    (S : Selection r) (L : Prices r h) (z : Depot F) (R : Hubs D H)
    (P : H → FamilyOut F (Fin n)) (f : Fin n → Prop)
    (m : Fin n → Fin n) (g : ↥S → Fin n) : Prop where
  stack : Stacked R (start z 0) P
  aux : Auxiliary R P f m (evalAt n z.1.1.2) (Front.paint n (start z 0).1.1)
  bij : Function.Injective R.tip
  pins : Pins f m g z.1.2
  quiet : ∀ j : Fin n, f j → z.1.1.2 j.val = 0
  value : ∀ i : ↥S, z.1.1.2 (m (g i)).val = -(2*L.price i.val)
  flat : ∀ i ∈ protectedAxes f m, (z.2 i.val).1 = 0
  meaning : Meaning R P f m g A w J

def Ready (A : Mat F r p) (w : Fin p → ℤ) (J : Selection p)
    (S : Selection r) (L : Prices r h) (z : Depot F) : Prop :=
  ∃ (n : ℕ) (U H : Type) (_ : Fintype U) (_ : Fintype H) (D : Family F (Fin n) U)
    (R : Hubs D H), ∃ P f m g, Chart A w J S L z R P f m g

theorem protected_of_home (s : ∀ i, f i → SingleGate R (R.ofAxis i) (m i))
    (i : Fin n) (b : f (Wedge.home R i)) : i ∈ protectedAxes f m := by
  refine ⟨_,b,?_⟩
  rcases R.cover i with e|⟨k,rfl⟩
  · exact Or.inl e
  · exact Or.inr ((s _ b).only k (R.own _).symm)

variable {z : Depot F}
namespace Chart
variable (a : Chart A w J S L z R P f m g)
include a

theorem ready [Fintype H] : Ready A w J S L z :=
  ⟨n,U,H,‹_›,‹_›,D,R,P,f,m,g,a⟩

theorem length : z.1.1.1.1.1 = n := a.stack.root.data.length

theorem tariff (i : ↥S) (v : ℤ) :
    fees R P (axis F (g i)) v ↔ ∃ K T, Augment A J S K T ∧ i.val ∈ S \ T ∧
      v = 2*slack w L J S K T := by
  apply a.meaning.fee a.pins a.aux
  intro j
  simp only [duty,evalAt,a.value,a.quiet _ (a.pins.marked j),add_zero]

theorem stacked (t : ℕ) : Stacked R (start z t) P :=
  ⟨⟨a.stack.root.data,a.stack.root.pair,a.stack.root.base,a.stack.root.same⟩,
    a.stack.clean,a.stack.saved⟩

theorem checked (t : ℕ) : Stacked R (trials z r t) P :=
  ⟨⟨a.stack.root.data,a.stack.root.pair,a.stack.root.base,a.stack.root.same⟩,
    a.stack.clean,a.stack.saved⟩

end Chart

end

/-! Retain all old stacks and the complete feasible-set semantics under an even change of prices supported on dummy parts. -/
section
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}

theorem reprice [Fintype H] {x : Cabinet F} {q : Mem ℤ}
    (a : Stacked R x P) (c : AllGates D f) (inj : Function.Injective R.tip)
    (head : ∀ i, f i → Wedge.home R i = i) (one : ∀ i, f i → SingleGate R (R.ofAxis i) (m i))
    (l : Pins f m g d) (t : ∀ i ∈ protectedAxes f m, (x.2 i.val).1 = 0)
    (u : Meaning R P f m g A w J)
    (pair : Front.Covers D q) (same : ∀ i : Fin n, tint (q i.val) = tint (x.1.1.1.2 i.val))
    (other : ∀ i : Fin n, ¬f (Wedge.home R i) → x.1.1.1.2 i.val = q i.val)
    (free : ∀ j : Fin n, f j → q j.val = 0)
    (value : ∀ i : ↥S, q (m (g i)).val = -(2*L.price i.val)) :
    Ready A w J S L (((x.1.1.1.1,q),d),x.2) := by
  have v (i : Fin n) (b : f (Wedge.home R i)) : (piles n x i).1 = 0 :=
    t _ (protected_of_home one i b)
  have j : ∀ i, ¬f (Wedge.home R i) →
      evalAt n x.1.1.1.2 i = evalAt n q i := other
  refine Chart.ready (R:=R) (m:=m) (g:=g) (f:=f)
    (P:=replaceTips R P f (evalAt n q) (Front.paint n x.1.1))
    ⟨⟨⟨a.root.data,pair,?_,?_⟩,a.clean,replace_load a.saved j v⟩,
      replace_aux a.saved j v paint_odd c head one,inj,l,free,value,t,?_⟩
  · intro i b
    change (0:ℤ) ≤ 0 + q i.val
    rw [free i (by by_contra y;exact b (c.offGate _ y)),zero_add]
  · intro i
    exact (same _).trans ((a.root.same i).trans (same _).symm)
  · intro T h w
    exact replace_payable _ |>.trans (u T h w)

def increase (z : Depot F) (r : ℕ) (live : Mem Bool) (b : Mem ℕ) : Depot F :=
  ((Ordinary.raised z.1.1 r live z.1.2 b,z.1.2),z.2)

theorem tint_even {u v : ℤ} (t : ℤ) (h : v = u + 2*t) : tint v = tint u := by
  apply Fin.ext
  simp only [tint];omega

/-! Adding twice the dual decrement to the remaining singleton endpoints, with exact scalar array addressing. -/
section

namespace Chart
variable (a : Chart A w J S L z R P f m g)
include a

open Ordinary
variable (l : ∀ i : Fin r, live i.val = true ↔ i ∈ S)
include l

theorem unchanged (j : Fin n) (v : ∀ i : ↥S, m (g i) ≠ j) :
    adds z.1.1.1.1.1 r live z.1.2 b j.val = 0 := by
  rw [adds,a.length,tab_in _ _ j.isLt,totalN]
  apply sum_eq_zero
  intro i _
  split
  next q =>
    simp only [Bool.and_eq_true] at q
    obtain ⟨p,z⟩ := q
    let a₀ := (⟨i,(l i).mp p⟩ : ↥S)
    exact (v a₀ (Fin.ext ((a.pins.slot a₀).symm.trans (of_decide_eq_true z)))).elim
  · rfl

theorem extra (i : ↥S) : adds z.1.1.1.1.1 r live z.1.2 b (m (g i)).val = b i.val.val := by
  rw [adds,a.length,tab_in _ _ (m (g i)).isLt,totalN,sum_eq_single i.val]
  · simp [a.pins.slot i,(l _).mpr i.property]
  · intro j _ u
    split
    next q =>
      simp only [Bool.and_eq_true] at q
      obtain ⟨p,z⟩ := q
      let a₀ := (⟨j,(l j).mp p⟩ : ↥S)
      have e' : m (g a₀) = m (g i) :=
        Fin.ext ((a.pins.slot a₀).symm.trans (of_decide_eq_true z))
      exact (u (congrArg Subtype.val (a.pins.inject e'))).elim
    · rfl
  · simp

theorem raised_ready [Fintype H]
    (v : ∀ i : ↥S, L.price i.val - (b i.val.val:ℤ) = L'.price i.val) :
    Ready A w J S L' (increase z r live b) := by
  let t := adds z.1.1.1.1.1 r live z.1.2 b
  let q := (raised z.1.1 r live z.1.2 b).2
  have y (j : Fin n) : q j.val = z.1.1.2 j.val + 2*(t j.val:ℤ) := by
    have e : j.val < z.1.1.1.1.1 := by rw [a.length];exact j.isLt
    simp only [q,raised,tab_in _ _ e,t]
  refine reprice (q:=q) a.stack a.aux.gates a.bij a.aux.head a.aux.single a.pins
    a.flat a.meaning ?_ (fun i => tint_even _ (y i)) ?_ ?_ ?_
  · intro i j u
    rw [y,y]
    have e : 0 ≤ z.1.1.2 i.val + z.1.1.2 j.val := a.stack.root.pair i j u
    omega
  · intro j h
    change z.1.1.2 j.val = _
    rw [y,show t j.val = 0 from a.unchanged l j (by
      rintro i rfl
      have e := a.pins.marked i
      exact h (by rw [Wedge.home,(a.aux.single _ e).mate.1,a.aux.head _ e];exact e))]
    simp
  · intro j h
    rw [y,show t j.val = 0 from a.unchanged l j (by
      rintro i rfl;exact a.aux.free (a.pins.marked i) h),a.quiet j h]
    simp
  · intro i
    rw [y,show t (m (g i)).val = b i.val.val from a.extra l i,a.value i]
    have := v i;omega

end Chart

theorem Ready.adjust (a : Ready A w J S L z)
    (l : ∀ i : Fin r, live i.val = true ↔ i ∈ S)
    (v : ∀ i : ↥S, L.price i.val - (b i.val.val:ℤ) = L'.price i.val) :
    Ready A w J S L' (increase z r live b) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,c⟩ := a
  exact c.raised_ready l v

end

end

end NR53.Branched
