import WeightedEdmonds.Search.Panels
import WeightedEdmonds.Tables.Reconstruction

noncomputable section
namespace UFast
open UCost WScaling WScaling.Interface WScaling.Change WScaling.Change.Schedule WScaling.Polynomial
open scoped Classical
variable {S : Spec} [Work S] {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)} {n m : X → ℕ}

def Oracle (E : Env S χ) (q : (x : X) → Family (n x) (m x) (S.k (χ x))) : Prop :=
  ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ b : (y : Y) → Fin (n (σ y)) → S.k (χ (σ y)), UCost.RCost.Center D b →
      ∀ i : (y : Y) → Fin (m (σ y)), N D (fun y => (i y).val) →
        F D (fun y => MvPolynomial.eval (b y) (q (σ y) (i y)))

structure Bundle (E : Env S χ) (g : (x : X) → Poly (n x) (S.k (χ x)))
    (p : (x : X) → Weight (n x)) (s : (x : X) → State (n x) (S.k (χ x))) : Prop where
  mu : I E (fun x => (s x).mu)
  prec : N E (fun x => (s x).prec.toNat)
  eval : Oracle E (fun x => current (g x) (p x) (s x).mu (s x).prec.toNat)

theorem Bundle.comp {g : (x : X) → Poly (n x) (S.k (χ x))}
    {p : (x : X) → Weight (n x)} {s : (x : X) → State (n x) (S.k (χ x))}
    (h : Bundle E g p s) (e : From E σ D) :
    Bundle D (fun y => g (σ y)) (fun y => p (σ y)) (fun y => s (σ y)) :=
  ⟨h.mu.comp e,h.prec.comp e,fun g => h.eval (e.trans g)⟩

end UFast

end

noncomputable section
namespace UFast
open UCost Fast
open scoped Classical
variable {S : Spec} [Work S] {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)} {n m t : X → ℕ}
    {a b : (x : X) → Row (n x) (S.k (χ x))} {u : (x : X) → S.k (χ x)}

theorem patch_center (ha : UCost.RCost.Center E a) {i : (x : X) → Fin (n x)}
    (hi : N E (fun x => (i x).val)) (hu : F E u) :
    UCost.RCost.Center E (fun x => Function.update (α := Fin (n x)) (β := fun _ => S.k (χ x)) (a x) (i x) (u x)) := by
  intro Y σ D e j hj
  simp only [Function.update_apply,Fin.ext_iff]
  exact F.branch (hj.eq (hi.comp e)) (hu.comp e) (ha e j hj)

def Emits (E : Env S χ) (r : (x : X) → Row (n x) (S.k (χ x)) → Prop) : Prop :=
  ∃ a : (x : X) → Row (n x) (S.k (χ x)), UCost.RCost.Center E a ∧ ∀ x, r x (a x)

theorem spin (hn : N E n) (hm : N E m) (r : (x : X) → ℕ → Row (n x) (S.k (χ x)) → Prop)
    (begin : Emits E (fun x => r x 0))
    (bound : ∃ b, Bits E b ∧ ∀ x j, j ≤ m x → ∀ z, r x j z →
      ∀ i, hgt (S.H (χ x)) (z i) ≤ b x)
    (next : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin (m (σ y)), N D (fun y => (i y).val) →
      ∀ z : (y : Y) → Row (n (σ y)) (S.k (χ (σ y))), UCost.RCost.Center D z →
      (∀ y, r (σ y) (i y).val (z y)) →
      Emits D (fun y => r (σ y) ((i y).val+1))) :
    Emits E (fun x => r x (m x)) := by
  obtain ⟨a,ha,h0⟩ := begin
  obtain ⟨b,hb,hB⟩ := bound
  let inv (x : X) (j : ℕ) (v : Val (S.K (χ x))) :=
    ∃ z, r x j z ∧ v = .vec (n x) (fun i => enc (S.H (χ x)) (z i))
  have h : HasRun E (fun x => inv x (m x)) := by
    apply P.iterate hm inv
    · exact ⟨_,ha.pack hn,fun x => ⟨_,h0 x,rfl⟩⟩
    · refine ⟨_,hn.small.nb.bits.max hb,?_⟩
      rintro x j hj _ ⟨z,hz,rfl⟩
      exact max_le_max le_rfl (Finset.sup_le fun i _ => (height_enc (S.H (χ x)) _).trans (hB x _ hj _ hz i))
    · intro Y σ D e t ht hlt v hv h
      unfold inv at h
      choose z hz he using h
      have hc : UCost.RCost.Center D z := by
        intro Z τ U g i hi
        refine ⟨(hv.congr he).get_comp g i hi,?_⟩
        exact (hb.comp (e.trans g)).mono fun y => hB _ _ (hlt _).le _ (hz _) _
      obtain ⟨z',hc',hg⟩ := next e (fun y => ⟨t y,hlt y⟩) ht z hc hz
      exact ⟨_,hc'.pack (hn.comp e),fun y => ⟨_,hg y,rfl⟩⟩
  obtain ⟨v,hv,hg⟩ := h
  unfold inv at hg
  choose z hz he using hg
  refine ⟨z,?_,hz⟩
  intro Y σ D e i hi
  exact ⟨(hv.congr he).get_comp e i hi,(hb.comp e).mono fun _ => hB _ _ le_rfl _ (hz _) _⟩

structure ListAccess (E : Env S χ) (v : (x : X) → Fin (m x) → Row (n x) (S.k (χ x))) : Prop where
  size : N E m
  get : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ i : (y : Y) → Fin (m (σ y)), N D (fun y => (i y).val) →
      UCost.RCost.Center D (fun y => v (σ y) (i y))

variable {v : (x : X) → Fin (m x) → Row (n x) (S.k (χ x))}

theorem ListAccess.comp (h : ListAccess E v) (e : From E σ D) :
    ListAccess D (fun y => v (σ y)) := ⟨h.size.comp e,fun g => h.get (e.trans g)⟩

theorem ListAccess.limit (h : ListAccess E v) (hn : N E n) :
    ∃ b, Bits E b ∧ ∀ x i j, hgt (S.H (χ x)) (v x i j) ≤ b x := by
  let z (x : X) (i : Fin (m x)) := Finset.univ.sup fun j => hgt (S.H (χ x)) (v x i j)
  have hz : ∃ b, Bits E b ∧ ∀ x i, z x i ≤ b x := by
    apply Bits.uniform h.size.small
    intro Y σ D e i hi
    exact Local.sup_bound (hn.comp e).small (fun g j hj => (h.get e i hi g j hj).bits)
  obtain ⟨b,hb,hz⟩ := hz
  exact ⟨_,hb,fun x i j => (Finset.le_sup (f := fun l => hgt (S.H (χ x)) (v x i l))
    (Finset.mem_univ j)).trans (hz x i)⟩

end UFast

end

noncomputable section
namespace UFast
open UCost Fast
open scoped Classical
variable {S : Spec} [Work S] {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)} {n m t : X → ℕ}
    {a b : (x : X) → Row (n x) (S.k (χ x))} {u : (x : X) → S.k (χ x)}

open WScaling.Change
variable {J : X → Type} [∀ x, Fintype (J x)]
    {R : (x : X) → J x → Row (n x) (S.k (χ x)) → Prop}
    {v : (x : X) → Fin (m x) → Row (n x) (S.k (χ x))}
    {bnd : X → ℕ}

structure Checks (E : Env S χ) (R : (x : X) → J x → Row (n x) (S.k (χ x)) → Prop)
    (bnd t : X → ℕ) : Prop where
  gridSize : N E t
  controls : ∀ x i, Controlled (R x i) (bnd x)
  room : ∀ x, Fintype.card (J x) * bnd x < t x
  test : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ a b c : (y : Y) → Row (n (σ y)) (S.k (χ (σ y))),
      UCost.RCost.Center D a → UCost.RCost.Center D b → UCost.RCost.Center D c →
      B D (fun y => Pass (R (σ y)) (a y) (b y) (c y))

theorem Checks.comp (h : Checks E R bnd t) (e : From E σ D) :
    Checks D (fun y => R (σ y)) (fun y => bnd (σ y)) (fun y => t (σ y)) :=
  ⟨h.gridSize.comp e,fun _ => h.controls _,fun _ => h.room _,fun g => h.test (e.trans g)⟩

theorem Checks.add (h : Checks E R bnd t) (ha : UCost.RCost.Center E a) (hb : UCost.RCost.Center E b) :
    ∃ z : (x : X) → Row (n x) (S.k (χ x)), UCost.RCost.Center E z ∧
      ∀ x, Pass (R x) (a x) (b x) (z x) ∧
      ∀ i, hgt (S.H (χ x)) (z x i) ≤ hgt (S.H (χ x)) (a x i) + (hgt (S.H (χ x)) (b x i) + 2*t x + 10) := by
  let w (x : X) (j : Fin (t x)) := a x + (grid (S.H (χ x)) j.val : S.k (χ x)) • (b x - a x)
  have hc : ListAccess E w := by
    refine ⟨h.gridSize,?_⟩
    intro Y σ D e j hj Z τ U g i hi
    have hx := ha (e.trans g) i hi
    have hy := hb (e.trans g) i hi
    exact hx.add ((F.grid (hj.comp g)).mul (hy.sub hx))
  have he (x : X) : ∃ j, Pass (R x) (a x) (b x) (w x j) := by
    obtain ⟨α,hα,hp⟩ := common_step (h.controls x) (a x) (b x) (pool (S.H (χ x)) (S.k (χ x)) (t x))
      (by rw [pool_card]; exact h.room x)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hα
    exact ⟨j,hp⟩
  obtain ⟨j,hj,hp⟩ := N.select h.gridSize
    (p := fun x j => Pass (R x) (a x) (b x) (w x j))
    (fun e j hj => h.test e _ _ _ (ha.comp e) (hb.comp e) (hc.get e j hj)) he
  refine ⟨_,hc.get (.refl E) j hj,fun x => ⟨hp x,?_⟩⟩
  exact fun i => height_step _ _ (j x)

theorem Checks.patch (h : Checks E R bnd t) (ha : UCost.RCost.Center E a)
    (hp : ∀ x i, R x i (a x)) (i : (x : X) → Fin (n x)) (hi : N E (fun x => (i x).val)) :
    ∃ j : (x : X) → Fin (t x), N E (fun x => (j x).val) ∧
      ∀ x q, R x q (Function.update (a x) (i x) (grid (S.H (χ x)) (j x).val)) := by
  let w (x : X) (j : Fin (t x)) := Function.update (α := Fin (n x))
    (β := fun _ => S.k (χ x)) (a x) (i x) (grid (S.H (χ x)) j.val)
  have he (x : X) : ∃ j, Pass (R x) (a x) (a x) (w x j) := by
    obtain ⟨α,hα,ht⟩ := replace_one (h.controls x) (a x) (hp x) (i x) (pool (S.H (χ x)) (S.k (χ x)) (t x))
      (by rw [pool_card]; exact h.room x)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hα
    exact ⟨j,ht⟩
  obtain ⟨j,hj,hs⟩ := N.select h.gridSize
    (p := fun x j => Pass (R x) (a x) (a x) (w x j)) (by
      intro Y σ D e j hj
      apply h.test e _ _ _ (ha.comp e) (ha.comp e)
      exact patch_center (a := fun y => a (σ y)) (i := fun y => i (σ y)) (ha.comp e)
        (hi.comp e) (F.grid hj)) he
  exact ⟨j,hj,fun x q => hs x q (Or.inl (hp x q))⟩

end UFast

end

noncomputable section
namespace UFast
open UCost Fast
open scoped Classical
variable {S : Spec} [Work S] {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)} {n m t : X → ℕ}
    {a b : (x : X) → Row (n x) (S.k (χ x))} {u : (x : X) → S.k (χ x)}

variable {w : ℕ}

theorem cloud_read (hn : N E n) (ht : N E t) (ha : UCost.RCost.Center E a) :
    ListAccess E (fun x => cloud (S.H (χ x)) w (t x) (a x)) := by
  have hv := (hn.add (.const 1)).mul ht
  refine ⟨hv.pow w,?_⟩
  intro Y σ D e i hi Z τ U g j hj
  let z := e.trans g
  have hc := ha z j hj
  unfold cloud scatter
  apply F.add hc
  apply F.sum_const
  intro l
  have hf := N.unradix (hv.comp e) (t := w) (j := i) hi l
  have hm := (hf.mod (ht.comp e)).comp g
  have hq := (hf.div (ht.comp e)).comp g
  exact F.branch (hq.eq hj) ((F.grid hm).sub hc) F.zero

end UFast

end

noncomputable section
namespace UFast
open UCost Fast
open scoped Classical
variable {S : Spec} [Work S] {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)} {n m t : X → ℕ}
    {a b : (x : X) → Row (n x) (S.k (χ x))} {u : (x : X) → S.k (χ x)}

open WScaling.Change
variable {J : X → Type} [∀ x, Fintype (J x)]
    {R : (x : X) → J x → Row (n x) (S.k (χ x)) → Prop}
    {v : (x : X) → Fin (m x) → Row (n x) (S.k (χ x))}
    {bnd : X → ℕ}

theorem Checks.merge (h : Checks E R bnd t) (hn : N E n) (hv : ListAccess E v)
    (he : ∀ x i, ∃ j, R x i (v x j)) :
    Emits E (fun x z => ∀ i, R x i z) := by
  obtain ⟨l,hl,hL⟩ := hv.limit hn
  let r (x : X) (s : ℕ) (z : Row (n x) (S.k (χ x))) :=
    (∀ i j, (j : Fin (m x)).val < s → R x i (v x j) → R x i z) ∧
    ∀ i, hgt (S.H (χ x)) (z i) ≤ 2 + s * (l x + 2*t x + 10)
  have h0 : Emits E (fun x => r x 0) := by
    refine ⟨fun _ _ => 0,fun _ _ _ => F.zero,fun x => ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim,?_⟩⟩
    simp only [zero_mul,add_zero]; exact fun _ => hgt_zero (S.H (χ x)) (S.k (χ x))
  have ht : Emits E (fun x => r x (m x)) := by
    apply spin hn hv.size r h0
    · refine ⟨_,(Bits.const 2).add (hv.size.small.bits.mul
        ((hl.add ((Bits.const 2).mul h.gridSize.small.bits)).add (.const 10))),?_⟩
      intro x s hs z hz i
      exact (hz.2 i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _)
    · intro Y σ D e j hj z hz hr
      obtain ⟨w,hw,hp⟩ := (h.comp e).add (a := z) (b := fun y => v (σ y) (j y)) hz
        (hv.get e j hj)
      refine ⟨w,hw,fun y => ⟨?_,?_⟩⟩
      · intro i a ha hi
        apply (hp y).1 i
        by_cases hb : a = j y
        · exact Or.inr (hb ▸ hi)
        · exact Or.inl ((hr y).1 i a (by omega) hi)
      · intro i
        apply ((hp y).2 i).trans
        rw [Nat.succ_mul (j y).val]
        have hh := (hr y).2 i
        have := hL (σ y) (j y) i
        omega
  obtain ⟨z,hz,hr⟩ := ht
  refine ⟨z,hz,?_⟩
  intro x i
  obtain ⟨j,hj⟩ := he x i
  exact (hr x).1 i j j.isLt hj

theorem Checks.reset (h : Checks E R bnd t) (hn : N E n) (a : (x : X) → Row (n x) (S.k (χ x)))
    (ha : UCost.RCost.Center E a) (he : ∀ x i, R x i (a x)) :
    Emits E (fun x z => (∀ i, R x i z) ∧ ∀ i, hgt (S.H (χ x)) (z i) ≤ t x + 2) := by
  obtain ⟨l,hl,hL⟩ := Local.center_bound hn.small ha
  let r (x : X) (s : ℕ) (z : Row (n x) (S.k (χ x))) :=
    (∀ i, R x i z) ∧ (∀ i : Fin (n x), i.val < s → hgt (S.H (χ x)) (z i) ≤ t x + 2) ∧
      ∀ i, hgt (S.H (χ x)) (z i) ≤ max (l x) (t x + 2)
  have h0 : Emits E (fun x => r x 0) :=
    ⟨a,ha,fun x => ⟨he x,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun i => (hL x i).trans (le_max_left ..)⟩⟩
  have ht : Emits E (fun x => r x (n x)) := by
    apply spin hn hn r h0
    · exact ⟨_,hl.max (h.gridSize.small.bits.add (.const 2)),fun _ _ _ _ h => h.2.2⟩
    · intro Y σ D e i hi z hz hr
      obtain ⟨j,hj,hp⟩ := (h.comp e).patch hz (fun y => (hr y).1) i hi
      refine ⟨_,patch_center (a := z) (i := i) (u := fun y => grid (S.H (χ (σ y))) (j y).val)
        hz hi (F.grid hj),fun y => ⟨hp y,?_,?_⟩⟩
      · intro a h
        by_cases he : a = i y
        · subst a
          rw [Function.update_self]
          exact (hgt_grid (S.H (χ (σ y))) (S.k (χ (σ y))) _).trans (by omega)
        · rw [Function.update_of_ne he]
          exact (hr y).2.1 _ (by omega)
      · intro a
        by_cases he : a = i y
        · subst a
          rw [Function.update_self]
          exact (hgt_grid (S.H (χ (σ y))) (S.k (χ (σ y))) _).trans ((Nat.add_le_add_right (j y).isLt.le 2).trans (le_max_right ..))
        · rw [Function.update_of_ne he]; exact (hr y).2.2 _
  obtain ⟨z,hz,hr⟩ := ht
  exact ⟨z,hz,fun x => ⟨(hr x).1,fun i => (hr x).2.1 _ i.isLt⟩⟩

theorem Checks.consolidate (h : Checks E R bnd t) (hn : N E n) (hv : ListAccess E v)
    (he : ∀ x i, ∃ j, R x i (v x j)) :
    Emits E (fun x z => (∀ i, R x i z) ∧ ∀ i, hgt (S.H (χ x)) (z i) ≤ t x + 2) := by
  obtain ⟨a,ha,hp⟩ := h.merge hn hv he
  exact h.reset hn a ha hp

end UFast

end
