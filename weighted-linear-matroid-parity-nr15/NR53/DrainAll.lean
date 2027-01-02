import NR53.HistoryWalk
import NR53.SealCompose
import NR53.UseMinor
import NR53.RecoverFees

/-! Remove one saved frame in every positive part. This is an induction on actual stack heights, used to recover mathematical labels without executing a reconstruction oracle. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Drain
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Recover Reprice Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {root : Fin n → Fin n} {A B : Matrix (Fin n) (Fin n) F}
  {u : Fin n → Fin n → F}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
  {K L : Type} [DecidableEq L] {τ : Task K n} {f : L → K}
  {T : Set H} {Z : Finset (Fin n)} {J : Finset L} {w : ℤ}

def clear (h : Fin n → Pile F) := fun i => Pile.resize (h i) 0
def before (R : Hubs D H) (p : Fin n → ℤ) (h : Fin n → Pile F) (i : Fin n) :=
  p i + adjust i.val (Wedge.home R i).val (h i).1
def active (R : Hubs D H) (h : Fin n → Pile F) (k : H) := 0 < (h (R.hub k)).1
abbrev Layer (R : Hubs D H) (p s : Fin n → ℤ) (h : Fin n → Pile F)
    (P : H → FamilyOut F (Fin n)) := Peel R s (before R p h) (clear h) P (active R h)

theorem head (a : Loaded R s p h P) (i : Fin n) :
    (h i).1 = (h (R.hub (R.ofAxis i))).1 := (a _).size i rfl

theorem layer (a : Loaded R s p h P) (t : ∀ i, s i % 2 = 1) :
    Nonempty (Layer R p s h P) := by
  have q (k) : Rim s (before R p h) (clear h) (R.hub k) {i | R.ofAxis i = k} (P k)
      (active R h k) := by
    have v : active R h k = endsAt (h (R.hub k)) (h (R.hub k)).1 := by
      simp [active,endsAt]
    rw [v]
    apply (a k).shorten (fun _ => le_rfl)
    · intro i e
      change R.ofAxis i = k at e
      rw [before,adjust,Wedge.home,e,(a k).size i e,stretch]
      split_ifs <;> omega
    · intro i e
      rw [clear,(a k).size i e,Nat.sub_self]
  obtain ⟨d,y⟩ := panels t q
  exact ⟨⟨d,y⟩⟩

theorem parent (r : View A root h (Wedge.home R) D.B u) :
    View A root (clear h) (Wedge.home R) D.B u := by
  refine ⟨r.fixed,fun j t => (r.trees j t).change (fun _ _ => Or.inl rfl)
    (fun _ _ => rfl),r.cross⟩

theorem source :
    startPrices (clear h) (Wedge.home R) (before R p h) = startPrices h (Wedge.home R) p := by
  funext i
  change p i + _ + adjust i.val _ 0 + buried i (h i) = p i + _ + buried i (h i)
  simp [adjust]

/-! Popping the top of every positive part preserves the original price and physical view. The sum of the heights strictly decreases unless the chart is flat. -/
section
variable (z : Layer R p s h P)
  (a : Loaded R s p h P) (v : ∀ i, TrueDepth (h i))

theorem previous : startPrices z.pile (Wedge.home z.hubs) (before R p h) =
    startPrices h (Wedge.home R) p := by
  rw [Released.price z (fun _ _ => rfl),source]

include a v
theorem opened (i : Fin n) : active R h (R.ofAxis i) ↔ 0 < (h i).2.1 := by
  rw [active,← head a]
  have := (v i).head
  omega

include z
theorem valid (i) : TrueDepth (z.pile i) := by
  refine Released.valid z (fun j _ => (v j).below) ?_ i
  intro j g
  exact (v j).resize (iff_of_true rfl ((v j).head.mpr
    (Nat.eq_zero_of_not_pos (mt (opened a v j).mpr g))))

theorem decrease (e : ∃ i, (h i).2.1 ≠ 0) : mass z.pile < mass h := by
  apply sum_lt_sum
  · intro i _
    change (if active R h (R.ofAxis i) then Pile.pop (clear h i) else clear h i).2.1 ≤ (h i).2.1
    split <;> simp [Pile.pop,clear,Pile.resize]
  · obtain ⟨i,u⟩ := e
    refine ⟨i,mem_univ _,?_⟩
    change (if active R h (R.ofAxis i) then Pile.pop (clear h i) else clear h i).2.1 < (h i).2.1
    rw [ite_eq_left ((opened a v i).mpr (Nat.pos_of_ne_zero u))]
    exact Nat.sub_lt (Nat.pos_of_ne_zero u) (by decide)

theorem untouched (e : (h i).2.1 = 0) : (z.pile i).2.1 = 0 ∧
    z.L (axis F i) = axis F i ∧ ∀ j, z.K i j = 0 := by
  have u := mt (opened a v i).mp (by omega)
  have t := Released.kept z u
  refine ⟨t.2.2.height.symm.trans e,t.2.1,?_⟩
  intro j
  simp [Peel.K,(z.valid _).stays u,still]

theorem stable (e : ∀ i ∈ Z, (h i).2.1 = 0) :
    (∀ i ∈ Z, (z.pile i).2.1 = 0) ∧ z.split.Stable Z := by
  refine ⟨fun i t => (untouched z a v (e i t)).1,?_⟩
  intro i l
  have u := (untouched z a v (e i l)).2
  exact ⟨u.1,fun j => (matrix_at z.K_alt i j).trans (u.2 j)⟩

end

/-! A chart with actual leaf numbers. A root is eligible only when every axis in it belongs to a real pair. Every paid product must be supported on exactly its declared axes and fixed singles. -/
section
variable {pay : L → ℤ} {Q : H → Tagged F (Fin n) L}

section

def owners (R : Hubs D H) (τ : Task K n) (f : L → K) (k : H) : Set L :=
  {i | R.ofAxis (τ.fst (f i)) = k}

def scope (τ : Task K n) (f : L → K) (J : Finset L) (Z : Finset (Fin n)) :=
  {i | i ∈ Z ∨ ∃ k ∈ J, τ.name i = f k}

structure Data (A : Matrix (Fin n) (Fin n) F) (τ : Task K n) (f : L → K)
    (pay : L → ℤ) (R : Hubs D H) (p s : Fin n → ℤ) (h : Fin n → Pile F)
    (P : H → FamilyOut F (Fin n)) (T : Set H) : Prop where
  visible : ∃ u, View A (Recording.label τ) h (Wedge.home R) D.B u
  clean : NoInside R D.B
  saved : Loaded R s p h P
  depth : ∀ i, TrueDepth (h i)
  odd : ∀ i, s i % 2 = 1
  unique : Function.Injective f
  real : ∀ i, R.ofAxis i ∈ T → ∃ j, τ.name i = f j
  fee : ∀ j, let q := startPrices h (Wedge.home R) p
             pay j = q (τ.fst (f j)) + q (τ.snd (f j))

structure Labeled (A : Matrix (Fin n) (Fin n) F) (τ : Task K n) (f : L → K)
    (pay : L → ℤ) (R : Hubs D H) (h : Fin n → Pile F)
    (P : H → FamilyOut F (Fin n)) (T : Set H) (Q : H → Tagged F (Fin n) L) : Prop where
  forgetful : (fun k => forget (Q k)) = P
  account : Account Q T pay (owners R τ f)
  test : ∀ {J Z w}, (∀ i ∈ Z, (h i).2.1 = 0) →
    Pays Q T J (matrixForm D.form) Z w → NonsingularOn A (scope τ f J Z)

variable (a : Data A τ f pay R p s h P T) (z : Layer R p s h P)
include a

theorem Data.lower : Data A τ f pay z.hubs (before R p h) s z.pile z.parts (z.boss ⁻¹' T) := by
  obtain ⟨u,v⟩ := a.visible
  refine ⟨Released.real_view z (parent v) a.clean,?_,z.loaded,valid z a.saved a.depth,a.odd,
    a.unique,?_,?_⟩
  · intro i j e;exact z.clean a.clean i j (congrArg Subtype.val e)
  · intro i e
    change z.boss (z.hubs.ofAxis i) ∈ T at e
    rw [z.belongs] at e
    exact a.real i e
  · intro j
    dsimp only
    rw [previous z]
    exact a.fee j

end

/-! After opening all frames every principal block is exactly one original pair. Its stored orientation is allowed to be reversed. -/
section
variable (a : Data A τ f pay R p s h P T) (b : ∀ i, (h i).2.1 = 0)

section

include a b

def pos (R : Hubs D H) (τ : Task K n) (f : L → K) (k : L) :=
  R.ofAxis (τ.fst (f k))

def tipAt (R : Hubs D H) (τ : Task K n) (f : L → K) (k : L) : U :=
  (R.exists_tip (pos R τ f k)).choose

omit a b in
theorem tip_tag (k : L) : R.tag (tipAt R τ f k) = pos R τ f k :=
  (R.exists_tip (pos R τ f k)).choose_spec

namespace Data

theorem same (i j : Fin n) : R.ofAxis i = R.ofAxis j ↔ τ.name i = τ.name j := by
  obtain ⟨u,t⟩ := a.visible
  rw [← home_iff]
  constructor
  · intro e
    have z := (t.base_eq b (fun i j h => a.clean i j ((home_iff _ _ _).mp h))).2 i j e
    exact (τ.right _).symm.trans ((congrArg τ.name z).trans (τ.right _))
  · exact fun c => t.covers _ _ (congrArg τ.snd c)

theorem owner (i : Fin n) (j : L) :
    R.ofAxis i = pos R τ f j ↔ τ.name i = f j := by
  rw [pos,a.same b,τ.left]

theorem pair (j : L) (i : Fin n) (e : R.ofAxis i = pos R τ f j)
    (d : i ≠ R.hub (pos R τ f j)) :
    (i = τ.fst (f j) ∧ R.hub (pos R τ f j) = τ.snd (f j)) ∨
    (i = τ.snd (f j) ∧ R.hub (pos R τ f j) = τ.fst (f j)) := by
  have q := τ.pairs i ((a.owner b i j).mp e)
  have r := τ.pairs _ ((a.owner b _ j).mp (R.own _))
  grind

theorem unique_tip (j : L) (i : Fin n) (e : R.ofAxis i = pos R τ f j)
    (d : i ≠ R.hub (pos R τ f j)) : i = R.tip (tipAt R τ f j) := by
  have u := a.pair b j i e d
  have v := a.pair b j (R.tip (tipAt R τ f j)) (tip_tag _) (by
    rw [← tip_tag (R:=R) (τ:=τ) (f:=f) j];exact R.diff _)
  have := τ.diff (f j)
  grind

theorem amount (j : L) (i : Fin n) (e : R.ofAxis i = pos R τ f j)
    (d : i ≠ R.hub (pos R τ f j)) : pay j = p i + p (R.hub (pos R τ f j)) := by
  have t : startPrices h (Wedge.home R) p = p :=
    funext (fun k => original_base (a.depth k) (b k) _ _ _)
  have v := a.fee j
  dsimp only at v
  rw [t] at v
  rcases a.pair b j i e d with ⟨u,m⟩|⟨u,m⟩ <;> rw [u,m,v]
  exact add_comm _ _

end Data

end

/-! All real leaves have a unique label. Their declared scalar price is the sum at both ends of the original pair, in either orientation. -/
section

include a b

def leafTags (R : Hubs D H) (τ : Task K n) (f : L → K)
    (p s : Fin n → ℤ) (k : H) : Tagged F (Fin n) L :=
  if e : ∃ i, pos R τ f i = k then
    Wedge.Recover.ordinary F p s (R.hub k) {i | R.ofAxis i = k} e.choose
  else fun J w b x y => J = ∅ ∧ leaf F p s (R.hub k) {i | R.ofAxis i = k} w b x y

namespace Data

theorem empty (k) : P k = leaf F p s (R.hub k) {i | R.ofAxis i = k} := by
  cases a.saved k with
  | flat _ _ _ t => exact t
  | high v _ e l =>
    have w := l _ v
    have t := (a.depth (R.hub k)).head.mpr (b _)
    exact False.elim (e.ne (t.symm.trans w))

theorem forget_leafTags : (fun k => forget (leafTags R τ f p s k)) = P := by
  funext k
  rw [a.empty b,leafTags]
  split
  · exact forget_ordinary _
  · funext w b x y
    exact propext ⟨fun ⟨_,_,t⟩ => t,fun q => ⟨_,rfl,q⟩⟩

theorem initial : Initial R T p s (tipAt R τ f) (leafTags R τ f p s) := by
  intro k t
  have v : ∃ i, pos R τ f i = k := by
    obtain ⟨j,e⟩ := a.real (R.hub k) (by rw [R.own];exact t)
    exact ⟨j,((a.owner b _ _).mpr e).symm.trans (R.own k)⟩
  refine ⟨v.choose,(tip_tag _).trans v.choose_spec,?_,by rw [leafTags,dite_eq_left v]⟩
  intro i r h
  exact a.unique_tip b _ _ (r.trans v.choose_spec.symm) (by rwa [v.choose_spec])

theorem book : Account (leafTags R τ f p s) T pay (owners R τ f) := by
  refine ⟨?_,?_,?_⟩
  · intro k t
    obtain ⟨j,e,_,r⟩ := a.initial b k t
    rw [tip_tag] at e
    have g : owners R τ f k = {j} := by
      ext i
      change pos R τ f i = k ↔ i = j
      rw [← e,pos,pos,a.same b,τ.left,τ.left,a.unique.eq_iff]
    rw [r,g,← e]
    intro I w b' x y h
    exact price_ordinary (F:=F) (s:=s) (p:=p) (j:=R.hub (pos R τ f j))
      (L:={i | R.ofAxis i = pos R τ f j}) j pay (a.amount b j) h
  · intro i _ j _ v
    exact Set.disjoint_left.mpr (fun _ x y => v (Eq.trans (Eq.symm x) y))
  · intro k t
    obtain ⟨j,_,_,r⟩ := a.initial b k t
    rw [r];exact Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩

end Data

end

/-! Identify the exact set of coordinates tested by the tagged product at the leaves, without imposing any orientation on old tips. -/
section

include a b

namespace Data

theorem reached (J : Finset L) (Z : Finset (Fin n)) :
    Set.range (injectPorts R Z (J.image (tipAt R τ f))) = scope τ f J Z := by
  ext i
  change _ ↔ i ∈ Z ∨ ∃ k ∈ J, τ.name i = f k
  constructor
  · rintro (⟨j|⟨⟨j,h⟩,e⟩,rfl⟩)
    · exact Or.inl j.property
    obtain ⟨l,t,rfl⟩ := mem_image.mp h
    refine Or.inr ⟨l,t,(a.owner b _ _).mp ?_⟩
    cases e
    · exact tip_tag _
    · exact (R.own _).trans (tip_tag _)
  · rintro (z|⟨k,w,t⟩)
    · exact ⟨.inl ⟨i,z⟩,rfl⟩
    let j : ↥(J.image (tipAt R τ f)) := ⟨_,mem_image_of_mem _ w⟩
    have y := (a.owner b i k).mpr t
    by_cases e : i = R.hub (pos R τ f k)
    · refine ⟨.inr (j,true),?_⟩
      exact (congrArg R.hub (tip_tag k)).trans e.symm
    · exact ⟨.inr (j,false),(a.unique_tip b k i y e).symm⟩

theorem test_flat (e : Initial R T p s (tipAt R τ f) Q)
    (d : Pays Q T J (matrixForm D.form) Z w) :
    NonsingularOn A (scope τ f J Z) := by
  obtain ⟨_,v⟩ := a.visible
  have y := (v.base_eq b (fun i j e => a.clean i j ((home_iff _ _ _).mp e))).1
  rw [y,← a.reached b]
  exact (d.regular e).2

end Data

end

end

/-! Regrouping labels across the actual stored plates and carrying all fixed zero-depth coordinates through the split. -/
section
variable (a : Data A τ f pay R p s h P T) (z : Layer R p s h P)

theorem owners_up :
    blocks (owners z.hubs τ f) z.boss = owners R τ f := by
  funext k
  ext i
  refine ⟨?_,fun g => ⟨z.hubs.ofAxis (τ.fst (f i)),(z.belongs _).trans g,rfl⟩⟩
  rintro ⟨j,rfl,e⟩
  exact (z.belongs _).symm.trans (congrArg z.boss e)

include a
theorem Data.lift {q : z.Tops → Tagged F (Fin n) L}
    (b : Labeled A τ f pay z.hubs z.pile z.parts (z.boss ⁻¹' T) q) :
    Labeled A τ f pay R h P T (Wedge.Recover.restore z.split q z.boss P) := by
  refine ⟨?_,?_,?_⟩
  · apply forget_restore
    rw [b.forgetful]
    exact z.backed
  · rw [← owners_up z]
    exact restore_account _ b.account (fun k _ => ((a.saved k).real a.odd).empty)
  · intro J Z w e g
    have v := stable z a.saved a.depth e
    apply b.test v.1 (w:=w)
    apply restore_pays z.split _ v.2 g
    intro k
    rw [congrFun b.forgetful k]
    intro w c x y r
    exact ((z.loaded k).place r).more
      (fun i h => (z.belongs i).symm.trans (congrArg z.boss h))

end

end

end NR53.Phys.Drain
