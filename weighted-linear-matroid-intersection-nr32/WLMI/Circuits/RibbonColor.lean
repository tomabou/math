import WLMI.Circuits.FamilyReuse
import WLMI.Tensors.Tradeoff

/-! # Charging the auxiliary axes to the rectangular product -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

variable {P Q S T : Family} {f g u' v' z r a' : ℕ → ℕ} {n : ℕ}

theorem spend (hf : Pos f) (ef : Expo f) (hg : Pos g) (eg : Expo g)
    (ez : Expo z)
    (h : Moves (P*dd a'*cc f*hh g) (Q*hh g))
    (hs : Moves (dd r) (T*cc z)) (hz : ∀ᶠ i in atTop, f i * g i ≤ z i) :
    Moves (P*dd a'*dd (fun i => g i^3)*dd r) (Q*(aa (fun i => g i*g i)*bb g)*T) := by
  have h₀ := hs.chain ((Moves.id T).mul (Moves.restrictC ez (ef.mul eg) (hf.mul hg) hz))
  have h₁ := (Moves.id (P*dd a'*dd (fun i => g i^3))).mul h₀
  have h₂ := (Moves.id (P*dd a'*cc f*T)).mul (drop_temp hg eg)
  have h₃ := h.mul (Moves.id T)
  have h₄ := ((Moves.id Q).mul (lift_temp hg eg)).mul (Moves.id T)
  apply h₁.chain
  apply Moves.chain _ (h₃.chain h₄)
  rw [cc_mul ef eg hf hg]
  apply h₂.adjust <;> ac_rfl

theorem longer_D {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    (powers (Weave.D m))^d = dd (fun i => m^(d*i)) := by
  rw [powers_D hm,←dd_pow (Expo.grow _) (Pos.grow hm)]
  exact congrArg dd (funext fun i => by rw [mul_comm d i,pow_mul])

theorem longer_A {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    (powers (Weave.A m))^d = aa (fun i => m^(d*i)) := by
  rw [powers_A hm,←aa_pow (Expo.grow _) (Pos.grow hm)]
  exact congrArg aa (funext fun i => by rw [mul_comm d i,pow_mul])

theorem longer_B {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    (powers (Weave.B m))^d = bb (fun i => m^(d*i)) := by
  rw [powers_B hm,←bb_pow (Expo.grow _) (Pos.grow hm)]
  exact congrArg bb (funext fun i => by rw [mul_comm d i,pow_mul])

theorem longer_C {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    (powers (Weave.C m))^d = cc (fun i => m^(d*i)) := by
  rw [powers_C hm,←cc_pow (Expo.grow _) (Pos.grow hm)]
  exact congrArg cc (funext fun i => by rw [mul_comm d i,pow_mul])

theorem spend_dims {x y w : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : 1 ≤ w)
    {d : ℕ} {j k v a : ℕ → ℕ} (hv : Pos v) (ev : Expo v)
    (hf : Pos f) (ef : Expo f) (ha : Pos a) (ea : Expo a)
    (hj : Pos j) (ej : Expo j) (hk : Pos k) (ek : Expo k)
    (hr : Pos r) (er : Expo r) (ez : Expo z)
    (h : Moves ((powers (D (x*y)))^d*dd a*cc f*hh v)
      ((powers (B x*A y*C w))^d*hh v))
    (hs : Moves (dd r) (bb j * aa k * cc z)) (hz : ∀ᶠ i in atTop, f i*v i ≤ z i) :
    Moves (dd (source x y d a v r)) (bb (top x d v j) * aa (bottom y d v k) *
      cc (fun i => w^(d*i))) := by
  have u := spend hf ef hv ev ez h hs hz
  rw [longer_D (Nat.mul_pos hx hy), powers_mul,powers_mul,mul_pow,mul_pow,
    longer_B hx,longer_A hy,longer_C hw] at u
  have ps (m : ℕ) (hm : 1 ≤ m) : Pos (fun i => m^(d*i)) :=
    Eventually.of_forall fun _ => Nat.one_le_pow _ _ hm
  have hu := Expo.rate (x*y) d
  have pu := ps _ (Nat.mul_pos hx hy)
  unfold source top bottom
  rw [dd_mul ((hu.mul ea).mul (ev.pow 3)) er ((pu.mul ha).mul (hv.pow 3)) hr,
      dd_mul (hu.mul ea) (ev.pow 3) (pu.mul ha) (hv.pow 3), dd_mul hu ea pu ha,
      bb_mul ((Expo.rate x d).mul ev) ej ((ps _ hx).mul hv) hj,
      bb_mul (Expo.rate x d) ev (ps _ hx) hv,
      aa_mul ((Expo.rate y d).mul (ev.mul ev)) ek ((ps _ hy).mul (hv.mul hv)) hk,
      aa_mul (Expo.rate y d) (ev.mul ev) (ps _ hy) (hv.mul hv)]
  apply u.adjust rfl
  ac_rfl

end WLMI.Design
end

/-! # Word alphabets for the auxiliary product -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Weave.Aux
variable {C D : Scope} {n m d a b : ℕ} {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

structure Ribbon where
  n : ℕ → ℕ
  m : ℕ → ℕ
  b : ℕ → ℕ
  a : ℕ → ℕ
  c : ℕ → ℕ
  long : ∀ k : ℕ, Expo (fun t => k ^ n t)
  pn : Poly n
  pm : Expo m
  pb : Expo b
  pa : Expo a
  pc : Expo c
  ac : ∀ t, 1 ≤ a t
  cc : ∀ t, 1 ≤ c t
  sub : ∀ t, m t ≤ n t

def spotEquiv (n : ℕ) : Bits n ≃ (Fin n → Bool) :=
  ⟨spot,lit,lit_spot,fun _ => funext fun _ => Bool.eq_iff_iff.mpr (by simp)⟩

def marks (x : Fin n → Option Bool) := lit (fun i => (x i).isSome)

theorem marks_atJ (j : Midpoint n m) : marks (atJ j) = j.1.val := by
  ext i; simp only [marks,mem_lit,onJ]

def signedMask (n m : ℕ) : Midpoint n m → {x : Fin n → Option Bool // #(marks x) = m} :=
  fun j => ⟨atJ j,by rw [marks_atJ,fixed]⟩

theorem signedMask_ok (n m : ℕ) : Bijective (signedMask n m) := by
  constructor
  · exact fun _ _ h => signed (congrFun (congrArg Subtype.val h))
  · rintro ⟨x,h⟩
    let s : Sets n m := ⟨marks x,mem_powersetCard.mpr ⟨subset_univ _,h⟩⟩
    let w : Fin m → Bool := fun j => (x ((idxS s).symm j).val).getD false
    refine ⟨(s,w),Subtype.ext (funext fun i => ?_)⟩
    change atJ (s,w) i = x i
    by_cases e : i ∈ s.val
    · have g : (x i).isSome = true := (mem_lit _ _).mp e
      simp only [atJ,dite_eq_left e,w,Equiv.symm_apply_apply]
      cases hx : x i <;> simp_all
    · have g : (x i).isSome ≠ true := fun h => e ((mem_lit _ _).mpr h)
      simp only [atJ,dite_eq_right e]
      cases hx : x i <;> simp_all

variable (G : Ribbon)
namespace Ribbon

abbrev words (A : Type) [Fintype A] [Nonempty A] :=
  (Band.std A).word G.n (G.long (count A))

abbrev bits : Band := ⟨fun t => Bits (G.n t),(G.words Bool).n,
  fun t => (spotEquiv (G.n t)).trans ((G.words Bool).num t),(G.words Bool).size⟩

abbrev pattern : Condition G.bits :=
  fun t s => s ∈ powersetCard (G.m t) (univ : Bits (G.n t))

theorem set_pos : ∀ t, Nonempty (Sets (G.n t) (G.m t)) :=
  fun t => nonempty_coe_sort.mpr (powersetCard_nonempty.mpr (by simpa using G.sub t))

abbrev sets : Band := by
  letI : ∀ t, Nonempty (Subtype (G.pattern t)) := G.set_pos
  exact G.bits.cut G.pattern

abbrev valid : Condition (G.words (Option Bool)) := fun t x => #(marks x) = G.m t

theorem mid_pos : ∀ t, Nonempty (Midpoint (G.n t) (G.m t)) :=
  fun t => ⟨(Classical.choice (G.set_pos t),fun _ => false)⟩

theorem mask_pos : ∀ t, Nonempty (Subtype (G.valid t)) :=
  fun t => (G.mid_pos t).map (signedMask _ _)

abbrev masks : Band := by
  letI := G.mask_pos
  exact (G.words (Option Bool)).cut G.valid

abbrev mid : Band := by
  letI := G.mid_pos
  exact ⟨fun t => Midpoint (G.n t) (G.m t),G.masks.n,
    fun t => (Equiv.ofBijective _ (signedMask_ok _ _)).trans (G.masks.num t),G.masks.size⟩

abbrev rows := Band.fin G.pa G.ac
abbrev cols := Band.fin G.pc G.cc

theorem mid_count (t : ℕ) : G.mid.n t = inner (G.n t) (G.m t) := by
  rw [← Band.card]
  exact size_mid _ _

theorem visible_size (t : ℕ) : G.sets.n t ≤ 2^(G.n t) := by
  rw [← Band.card]
  exact sets_le _ _

end Ribbon
end WLMI.Design
end

/-! # Coordinate access and tests for support masks -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Weave.Aux
variable {C D : Scope} {n m d a b : ℕ} {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

namespace Ribbon
variable {G : Ribbon} {x y : C.Item G.bits} {j : C.Item G.mid}
  {i : ∀ p, C.D p → Fin (G.n p.t)}

theorem digit {u : C.Item (G.words A)} (hu : Rep C (G.words A) u)
    (hi : NatG C (fun p w => (i p w).val)) :
    Rep C (.std A) (fun p w => u p w (i p w)) :=
  Rep.digit (C:=C) (U:=.std A) (d:=G.n) (i:=i) hu G.pn.expo hi

theorem map {u : C.Item (G.words A)} (hu : Rep C (G.words A) u) (f : A → B) :
    Rep C (G.words B) (fun p w k => f (u p w k)) := by
  let n : C.Aux := fun p _ => G.n p.t
  let k : ∀ p, (C.each n).D p → Fin (G.n p.t) := fun _ v => v.2
  exact Rep.word G.pn.expo ((digit (G:=G) (i:=k) (hu.each n) (NatG.index _)).map f)

theorem word (hx : Rep C G.bits x) :
    Rep C (G.words Bool) (fun p w => spot (x p w)) := hx

theorem support {u : C.Item (G.words Bool)} (hu : Rep C (G.words Bool) u) :
    Rep C G.bits (fun p w => lit (u p w)) := by
  change Rep C (G.words Bool) (fun p w => spot (lit (u p w)))
  exact hu.change fun _ _ => ((spotEquiv _).apply_symm_apply _).symm

theorem mem (hx : Rep C G.bits x) (hi : NatG C (fun p w => (i p w).val)) :
    Test C (fun p w => i p w ∈ x p w) :=
  ((digit (G:=G) (i:=i) (word hx) hi).test (· = true)).change fun _ _ => spot_on _ _

theorem size (hx : Rep C G.bits x) :
    NatG C (fun p w => #(x p w)) := by
  let n : C.Aux := fun p _ => G.n p.t
  let k : ∀ p, (C.each n).D p → Fin (G.n p.t) := fun _ v => v.2
  have h := mem (G:=G) (i:=k) (hx.each n) (NatG.index _)
  refine (NatG.sumFin (f:=fun p w u => if u ∈ x p w then 1 else 0)
    (NatG.slot G.pn.expo) (Fits.cap G.pn.expo) (Gen.ite h (NatG.const 1) (NatG.const 0))).change
    fun p w => ?_
  simp

theorem observe (G : Ribbon) : Observable G.bits G.pattern := by
  intro C x hx
  exact ((size hx).eq (NatG.slot G.pm)).change fun p w => by simp [pattern]

theorem readSet {z : C.Item G.sets} (hz : Rep C G.sets z) :
    Rep C G.bits (fun p w => (z p w).val) := by
  let : ∀ t, Nonempty (Subtype (G.pattern t)) := G.set_pos
  exact hz.out G.observe

theorem visible (G : Ribbon) : Observable (G.words (Option Bool)) G.valid := by
  intro C x hx
  exact (size (support (map hx Option.isSome))).eq (NatG.slot G.pm)

theorem signs (hj : Rep C G.mid j) :
    Rep C (G.words (Option Bool)) (fun p w => atJ (j p w)) := by
  let := G.mask_pos
  have h : Rep C G.masks (fun p w => signedMask _ _ (j p w)) := hj
  exact h.out G.visible

theorem midSet (hj : Rep C G.mid j) :
    Rep C G.sets (fun p w => (j p w).1) := by
  let : ∀ t, Nonempty (Subtype (G.pattern t)) := G.set_pos
  refine Rep.cut G.observe ?_
  exact (support (map (signs hj) Option.isSome)).change fun _ _ => marks_atJ _

end Ribbon
end WLMI.Design
end

/-! # Finding prescribed colors in numbered neighborhoods -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

structure Incidence (U V : Band) where
  sets : ∀ t, U.Obj t → Finset (V.Obj t)
  program : ∀ {C : Scope} {x : C.Item U} {y : C.Item V},
    Rep C U x → Rep C V y → Test C (fun p w => y p w ∈ sets p.t (x p w))

namespace Incidence
variable {U V W : Band} {C : Scope} {t l : ℕ} (T : Incidence U V)

def survey : Survey V.n U.n where
  width := V.size
  size := U.size
  set t i := (T.sets t ((U.num t).symm i)).map (V.num t).toEmbedding
  member := by
    intro C z x hz hx
    refine (T.program (Rep.decode U z hz) (Rep.decode V x hx)).change fun p w => ?_
    simp

def label (W : Band) (t : ℕ) (x : V.Obj t) :=
  W.modulo t (T.survey.labels W.n t (V.num t x))

def seek (W : Band) (t : ℕ) (z : U.Obj t) (u : W.Obj t) :=
  V.modulo t (T.survey.witness W.n t (U.num t z) (W.num t u).val)

theorem label_gen {x : C.Item V} (W : Band) (hx : Rep C V x) :
    Rep C W (fun p w => T.label W p.t (x p w)) :=
  W.load (T.survey.label W.size _ hx.nat)

theorem seek_gen {z : C.Item U} {u : C.Item W} (hz : Rep C U z) (hu : Rep C W u) :
    Rep C V (fun p w => T.seek W p.t (z p w) (u p w)) :=
  V.load (T.survey.locate W.size _ hz.nat hu.nat)

theorem find (h : ∀ z, W.n t*l ≤ #(T.sets t z)) (ht : U.n t * W.n t < 2^l)
    (z : U.Obj t) (u : W.Obj t) :
    T.seek W t z u ∈ T.sets t z ∧ T.label W t (T.seek W t z u) = u := by
  have hm : ∀ z, W.n t*l ≤ #(T.survey.set t z) := by
    intro x
    change _ ≤ #((T.sets t ((U.num t).symm x)).map _)
    rw [card_map]
    exact h _
  obtain ⟨x,hx,g,e⟩ := T.survey.guarantee (c:=W.n) (W.nonzero t) hm ht
    (U.num t z) (W.num t u)
  obtain ⟨v,hv,hv'⟩ := Finset.mem_map.mp g
  change V.num t v = x at hv'
  have r : T.seek W t z u = v := by
    unfold seek
    rw [← hx,← hv',Band.mod_num]
  rw [r]
  refine ⟨by simpa using hv,?_⟩
  unfold label
  rw [hv',e,Band.mod_num]

end Incidence
end WLMI.Design
end

/-! # Both prescribed support systems have enough colors -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Weave.Aux
variable {C D : Scope} {n m d a b : ℕ} {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

namespace Ribbon
variable {G : Ribbon} {x y : C.Item G.bits} {j : C.Item G.mid}
  {i : ∀ p, C.D p → Fin (G.n p.t)}

theorem smaller (hx : Rep C G.bits x) (hy : Rep C G.bits y) :
    Test C (fun p w => x p w ⊆ y p w) := by
  let n : C.Aux := fun p _ => G.n p.t
  let k : ∀ p, (C.each n).D p → Fin (G.n p.t) := fun _ v => v.2
  have h := mem (G:=G) (i:=k) (hx.each n) (NatG.index _)
  have e := mem (G:=G) (i:=k) (hy.each n) (NatG.index _)
  exact Test.allFin (P:=fun p w i => i ∈ x p w → i ∈ y p w)
    (NatG.slot G.pn.expo) (Fits.cap G.pn.expo) (h.imp e)

theorem opposite (hx : Rep C G.bits x) :
    Rep C G.bits (fun p w => (x p w)ᶜ) := by
  refine (support (map (word hx) Bool.not)).change ?_
  intro p w
  ext i
  simp [spot]

variable (G : Ribbon)
def inside : Incidence G.sets G.bits where
  sets _ s := s.val.powerset
  program := by
    intro C x y hx hy
    exact (smaller hy (readSet hx)).change fun _ _ => mem_powerset.symm

def outside : Incidence G.sets G.bits where
  sets t s := powersetCard (G.b t) s.valᶜ
  program := by
    intro C x y hx hy
    exact ((smaller hy (opposite (readSet hx))).and
      ((size hy).eq (NatG.slot G.pb))).change fun _ _ => mem_powersetCard.symm

structure Ready (t : ℕ) : Prop where
  a : G.a t ≤ 2^(G.n t)
  c : G.c t ≤ 2^(G.n t)
  ar : G.a t*(2*G.n t+1) ≤ 2^(G.m t)
  cr : G.c t*(2*G.n t+1) ≤ (G.n t - G.m t).choose (G.b t)

variable {G} {t : ℕ}
theorem colors {q : ℕ} (h : q ≤ 2^(G.n t)) :
    G.sets.n t * q < 2^(2*G.n t+1) := by
  refine (Nat.mul_le_mul (G.visible_size t) h).trans_lt ?_
  rw [←pow_add,two_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem inner_hit (h : G.Ready t) (s : G.sets.Obj t) (p : G.rows.Obj t) :
    G.inside.seek G.rows t s p ⊆ s.val ∧
    G.inside.label G.rows t (G.inside.seek G.rows t s p) = p := by
  have f := G.inside.find (W:=G.rows) (t:=t) (l:=2*G.n t+1) (fun z => by
    change _ ≤ #z.val.powerset
    rw [card_powerset,fixed]
    exact h.ar) (colors h.a) s p
  exact ⟨mem_powerset.mp f.1,f.2⟩

theorem outer_hit (h : G.Ready t) (s : G.sets.Obj t) (p : G.cols.Obj t) :
    (G.outside.seek G.cols t s p ⊆ s.valᶜ ∧ #(G.outside.seek G.cols t s p) = G.b t) ∧
    G.outside.label G.cols t (G.outside.seek G.cols t s p) = p := by
  have f := G.outside.find (W:=G.cols) (t:=t) (l:=2*G.n t+1) (fun z => by
    change _ ≤ #(powersetCard (G.b t) z.valᶜ)
    rw [card_powersetCard,card_compl,fixed,Fintype.card_fin]
    exact h.cr) (colors h.c) s p
  exact ⟨mem_powersetCard.mp f.1,f.2⟩

def paint (h : G.Ready t) : Coloring (G.n t) (G.m t) (G.b t) (G.a t) (G.c t) where
  row := G.inside.seek G.rows t
  col := G.outside.seek G.cols t
  nameR := G.inside.label G.rows t
  nameC := G.outside.label G.cols t
  row_in s p := (inner_hit h s p).1
  col_out s p := (outer_hit h s p).1.1
  col_size s p := (outer_hit h s p).1.2
  matchR s p := (inner_hit h s p).2
  matchC s p := (outer_hit h s p).2

end Ribbon
end WLMI.Design
end
