import NR53.BadgePeel
import NR53.BadgeMatch

/-! Restore ownership, depth and exact tags for each of the children. This need only be checked inside the parent part. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Drain
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Recover Reprice Classical

section
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {root : Fin n → Fin n} {A B : Matrix (Fin n) (Fin n) F}
  
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
  {K L : Type} [DecidableEq L] {τ : Task K n} {f : L → K}
  {T : Set H} {Z : Finset (Fin n)} {J : Finset L} {w : ℤ}
variable {pay : L → ℤ} {Q : H → Tagged F (Fin n) L}
variable {v : Inventory F L n} {k : H} {α : Fin n → L → Prop}
local notation "T₀" => (unchecked F L n)
variable {N : H → Fin n → Tagged F (Fin n) L}
variable (z : Layer R p s h P)
  (u : ∀ k ∈ T, Contents α (unchecked F L n) s (R.hub k) {i | R.ofAxis i = k} (Q k) (z.d k) (N k))

include u

theorem identified_below (t : ∀ i, s i % 2 = 1) :
    Badged α T₀ z.hubs s (before R p h) z.pile (z.boss ⁻¹' T) (Badged.children z N) ∧
      Tags (z.boss ⁻¹' T) (Badged.children z N) z.parts := by
  constructor
  · intro k v
    have e := (z.same k.val).mp k.property
    have j := u (R.ofAxis k.val) v
    change Badge α T₀ s (before R p h) z.pile k.val {i | z.name i = k} (N (R.ofAxis k.val) k.val)
    rw [z.child]
    apply (j.lower _ e).move flexible_unchecked t
    · intro i d;exact (z.valid _).price i ((z.valid _).inside.subset k.val e d)
    · intro i d
      have a : R.ofAxis i = R.ofAxis k.val := (z.valid _).inside.subset k.val e d
      simpa only [a] using z.past i
  · intro k v
    exact (u _ v).cover k.val ((z.same k.val).mp k.property)

theorem covers_lift {G : z.Tops → Tagged F (Fin n) L}
    (e : Tags T Q P)
    (b : Includes (z.boss ⁻¹' T) (Badged.children z N) G) :
    Includes T Q (Wedge.Recover.restore z.split G z.boss P) := by
  intro k t J w l x y m
  obtain ⟨a,⟨w',b',c⟩,r⟩ := Badged.downstairs z (N:=N) (u k t) m
  refine ⟨?_,a,⟨w',b',c.weaker ?_⟩,r⟩
  · rw [← e k t];exact ⟨J,m⟩
  · intro j g; exact b j (by change z.boss j ∈ T; rwa [show z.boss j = k from g])

end

/-! A blank layer acts as the identity on a part with no outer frame. It retains every selected label. -/
section
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {root : Fin n → Fin n} {A B : Matrix (Fin n) (Fin n) F}
  {u : Fin n → Fin n → F}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
  {K L : Type} [DecidableEq L] {τ : Task K n} {f : L → K}
  {T : Set H} {Z : Finset (Fin n)} {J : Finset L} {w : ℤ}
variable {pay : L → ℤ} {Q : H → Tagged F (Fin n) L}
variable {v : Inventory F L n} {k : H} {α : Fin n → L → Prop}

section
local notation "T₀" => (unchecked F L n)
variable (a : Data A τ f pay R p s h P T)
  (b : Badged α (unchecked F L n) R s p h T Q) (e : Tags T Q P)

theorem still_mark (g : Badge α v s p h (R.hub k) {i | R.ofAxis i = k} (Q k))
    (cover : forget (Q k) = P k) :
    Contents α v s (R.hub k) {i | R.ofAxis i = k} (Q k) (still R p h (P k)) (fun _ => Q k) := by
  refine ⟨?_,fun _ _ => cover,?_⟩
  · intro j m
    change j ∈ centers (Wedge.home R) {i | R.ofAxis i = k} at m
    rw [still_centers,Set.mem_singleton_iff] at m
    subst j
    rw [by_hub] at g
    exact g
  · intro J w b x y d
    refine ⟨x,⟨b,y,?_⟩,still_expose _ _ _ _ _ (g.shelf.place ⟨J,d⟩)⟩
    change Use (fun _ : Fin n => Q k) (centers (Wedge.home R) {i | R.ofAxis i = k}) J w b x y
    rw [still_centers]
    simpa using (Use.take (Q:=fun _ : Fin n => Q k) (S:={R.hub k}) (Set.mem_singleton _) d
      (.empty _))

include a b e
theorem Data.plate :
    ∃ (z : Layer R p s h P) (N : H → Fin n → Tagged F (Fin n) L),
      ∀ k ∈ T, Contents α T₀ s (R.hub k) {i | R.ofAxis i = k} (Q k) (z.d k) (N k) := by
  obtain ⟨y⟩ := layer a.saved a.odd
  have choose (k : H) :
      ∃ d G, Panel R s (before R p h) (clear h) P (active R h) k d ∧
      (k ∈ T → Contents α T₀ s (R.hub k) {i | R.ofAxis i = k} (Q k) d G) := by
    by_cases m : k ∈ T
    · by_cases r : active R h k
      · obtain ⟨d,G,v,c⟩ := (b k m).unseal (r:=before R p h) (h':=clear h) r
          (fun i t => by
            rw [before,adjust,Wedge.home,show R.ofAxis i = k from t,(a.saved _).size i t,stretch]
            split_ifs <;> omega) (fun _ _ => rfl)
        rw [e k m] at v
        exact ⟨d,G,⟨v.info,v.price,v.lower,fun _ => v,fun h => (h r).elim⟩,fun _ => c⟩
      · refine ⟨y.d k,fun _ => Q k,y.valid k,fun _ => ?_⟩
        rw [(y.valid k).stays r]
        apply still_mark _ (e k m)
        have z (i) (t : R.ofAxis i = k) : (h i).1 = 0 :=
          ((a.saved k).size i t).trans (Nat.eq_zero_of_not_pos r)
        exact (b k m).move flexible_unchecked a.odd
          (fun i u => by simp [before,z i u,adjust]) (fun i u => ⟨z i u,rfl,fun _ _ => rfl⟩)
    · exact ⟨y.d k,fun _ => Q k,y.valid k,fun t => (m t).elim⟩
  choose d G v c using choose
  exact ⟨⟨d,v⟩,G,c⟩

end

/-! At empty height the original name is forced by the physical pair. The orientation of a pair may have changed. -/
section

def identified (τ : Task K n) (f : L → K) (i : Fin n) (j : L) := τ.name i = f j

variable (a : Data A τ f pay R p s h P T)
  (b : Badged (identified τ f) v R s p h T Q)
include a b

theorem Data.equal_at (r : ∀ i, (h i).2.1 = 0) (m : k ∈ T) :
    Q k = leafTags R τ f p s k := by
  cases b k m with
  | leaf g d e u y z =>
    have h : pos R τ f u = k := ((a.owner r _ _).mpr y).symm.trans (R.own _)
    have j : ∃ i, pos R τ f i = k := ⟨u,h⟩
    have l := j.choose_spec
    have c : u = j.choose := by
      apply a.unique
      exact y.symm.trans ((a.owner r _ j.choose).mp ((R.own k).trans l.symm))
    rw [leafTags,dite_eq_left j,z,c]
  | high g _ t l =>
    have w := l _ g
    have u := (a.depth (R.hub k)).head.mpr (r _)
    exact False.elim (t.ne (u.symm.trans w))

end

/-! Each label set that can be recovered from the local records is admitted by a single globally consistent interpretation of the physical stack. -/
section
variable (a : Data A τ f pay R p s h P T)
  (b : Badged (identified τ f) (unchecked F L n) R s p h T Q)

include a b

theorem Data.unwind (e : Tags T Q P) :
    ∃ G, Labeled A τ f pay R h P T G ∧ Includes T Q G := by
  generalize y : mass h = m
  induction m using Nat.strong_induction_on generalizing U H p h with
  | h m ih =>
  by_cases flat : ∀ i, (h i).2.1 = 0
  · refine ⟨_,⟨a.forget_leafTags flat,a.book flat,fun _ => a.test_flat flat (a.initial flat)⟩,?_⟩
    intro k t
    rw [a.equal_at b flat t]
    exact fun _ _ _ _ _ v => v
  obtain ⟨z,N,v⟩ := a.plate b e
  obtain ⟨b',e'⟩ := identified_below z v a.odd
  obtain ⟨G,g,l⟩ := ih _ ((decrease z a.saved a.depth (not_forall.mp flat)).trans_eq y)
    (a.lower z) b' e' rfl
  exact ⟨_,a.lift z g,covers_lift z v e l⟩

theorem Data.correct (u : (fun k => forget (Q k)) = P) :
    Labeled A τ f pay R h P T Q := by
  obtain ⟨G,c,y⟩ := a.unwind b (fun k _ => congrFun u k)
  refine ⟨u,⟨?_,c.account.dis,fun k e => (b k e).empty⟩,?_⟩
  · intro k l J w d x v h;exact c.account.price k l (y k l J w d x v h)
  · intro J Z w l t
    obtain ⟨x,⟨d,v,z⟩,h⟩ := t
    exact c.test l (w:=w) ⟨x,⟨d,v,z.weaker y⟩,h⟩

end

end

end NR53.Phys.Drain
