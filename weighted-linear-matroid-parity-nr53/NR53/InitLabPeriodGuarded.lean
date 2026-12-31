import NR53.InitLabPeriodAssigned
import NR53.OpenProof
import NR53.Badge
import NR53.InitLabPeriodExpand
import NR53.InitLabPeriodStops
import NR53.InitLabPeriodCompressed
import NR53.InitLabPeriodStopsLow

/-! The unextended tag at an archived subtree has unit full and tight outputs for an empty selection. The proof uses the actual raw preimage and the star span. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F} {w v : ℤ}
variable {A : Tagged F (Fin n) (Fin m)} {Q : Fin n → Tagged F (Fin n) (Fin m)}
  {a : Partition n}
variable {π : Fin n → ℤ} {t₁ : Palette n m} {α : Fin n → Fin m → Prop}
  {v₁ : Inventory F (Fin m) n}

def BlankId (A : Tagged F (Fin n) (Fin m)) :=
  ∀ {w b x y}, A ∅ w b x y → w = 0 ∧ x = 1 ∧ y = 1

theorem blank_use {S : Set (Fin n)} {J : Finset (Fin m)}
    {x y : Ext F (Fin n → F)} (h : Use Q S J w v x y) (e : J = ∅)
    (d : ∀ i ∈ S, BlankId (Q i)) : w = 0 ∧ x = 1 ∧ y = 1 := by
  induction h with
  | empty => exact ⟨rfl,rfl,rfl⟩
  | @take S k w b u t x y a c J K m q _ ih =>
    obtain ⟨rfl,rfl⟩ := union_eq_empty.mp e
    obtain ⟨rfl,rfl,rfl⟩ := d k m q
    obtain ⟨rfl,rfl,rfl⟩ := ih rfl (fun i h => d i h.1)
    simp

theorem blank_from_raw (g : Realizes p s (Recover.forget A) (stars F j L))
    (b : Takes (Use Q (centers B.pin L)) A (B.expose j))
    (d : ∀ k ∈ centers B.pin L, BlankId (Q k)) : BlankId A := by
  intro w c x y e
  obtain ⟨z,⟨_,_,a⟩,rfl⟩ := b e
  obtain ⟨rfl,rfl,_⟩ := blank_use a rfl d
  have k : B.expose j 1 = 1 := by rw [Plate.expose,Form.one,map_one]
  rw [k] at e ⊢
  have v := (g.bound ⟨_,e⟩).1
  have m := (v.scalar.1 (by simp)).2
  subst c
  have e' := v.focus_unique .nil j
  have s₀ : y ∈ Submodule.span F (stars F j L) := by
    rw [← g.span];exact Submodule.subset_span ⟨_,_,_,_,e⟩
  rw [focus_span _ _ s₀,focus_empty] at e'
  exact ⟨rfl,rfl,e'⟩

theorem badge_blank (b : Badge α v₁ s p u j L A) : BlankId A := by
  induction b with
  | leaf _ _ _ _ _ e =>
    rw [e]
    rintro _ _ _ _ (⟨_,a,_,b,c⟩|⟨z,_⟩)
    · exact ⟨a,b,c⟩
    · simp at z
  | high _ _ r _ _ _ _ _ _ _ f _ v _ ih =>
    exact blank_from_raw (f _ r) v ih

/-! The prices and ownership of archived pair labels pass through a branch even when its current outer price has changed. -/
theorem badge_priced (b : Badge α v₁ s p u j L A)
    (v : Past u π p j L) (y : Assigned t₁ π u j L)
    (id : ∀ i k, α i k → t₁.role i = some k) :
    Recover.Priced A {i | t₁.keys.owner (i.castAdd n) ∈ L}
      (fun i => t₁.keys.fee (i.castAdd n)) := by
  induction b with
  | @leaf p h j L A g other e k nm eqn =>
    rw [eqn]
    have cost (i) (a : i ∈ L) (u : i ≠ j) :
        t₁.keys.owner (k.castAdd n) = j ∧ t₁.keys.fee (k.castAdd n) = p i + p j := by
      have b := y i a j u (ite_eq_left ((v i a).1.head.mp (e i a)).symm)
      rw [← v.leaf e _ a,← v.leaf e _ g]
      simpa only [Palette.honors,id _ _ nm] using b
    obtain ⟨i,a,t⟩ := other
    have z : t₁.keys.owner (k.castAdd n) ∈ L := by rw [(cost i a t).1];exact g
    intro J w b x y h
    obtain ⟨s,c⟩ := price_ordinary k (fun i => t₁.keys.fee (i.castAdd n))
      (fun i a r => (cost i a r).2) h
    exact ⟨s.trans (Set.singleton_subset_iff.mpr z),c⟩
  | @high p h j L A B t G _ _ _ l pr pts info _ _ _ _ _ a _ ih =>
    let blocks (k : Fin n) := {i : Fin m | t₁.keys.owner (i.castAdd n) ∈ B.cell k}
    have e : (centers B.pin L).PairwiseDisjoint blocks := by
      intro i _ j _ u
      exact Set.disjoint_left.mpr fun _ m n => u ((Eq.symm m).trans n)
    intro J w b x y' g
    obtain ⟨_,⟨_,_,a⟩,_⟩ := a g
    exact use_priced (Z:={i : Fin m | t₁.keys.owner (i.castAdd n) ∈ L}) (fun i k => ih _ k (v.previous pts info l pr k) (y.previous pts info k))
      e (fun i h {k} u => @info.subset i h (t₁.keys.owner (k.castAdd n)) u) a

theorem badge_holds (b : Badge α v₁ s p u j L A)
    (v : Past u π p j L) (y : Assigned t₁ π u j L)
    (id : ∀ i k, α i k → t₁.role i = some k) :
    t₁.keys.Holds L (extendIds A) :=
  extend_holds _ (Badge.empty b) (fun {_ _ _ _} h => (badge_blank b h).2.2)
    (badge_priced b v y id)

end

/-! The representative of each ordinary pair determines its unique role on every protected subtree. -/
section
open Finset Front Phys Skew Skew.Hubs Wedge Phys.Reader Wedge.Recover
open scoped Classical
variable {F G U : Type} [Field F] [DecidableEq F] {n m H d t N : ℕ}
  {i j a k : Fin n} {L K : Set (Fin n)} {s p π r : Fin n → ℤ}
  {u g z z' : Fin n → Pile F} {B : Plate F n} {P : FamilyOut F (Fin n)}
  {γ : Fin n → Bool} {root : Fin n → Fin n} {c : Stock F} {t₁ : Palette n m}
  {A : Tagged F (Fin n) (Fin m)} {α : Fin n → Fin m → Prop}
  {μ ρ : Fin n → ℕ} {σ τ : Fin n → Set (Fin n) → Prop}
  {x y : Cabinet F}
variable [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ G}
  {S : Set G} {pieces : G → FamilyOut F (Fin n)}
variable {π' : Fin n → ℤ} {M : Set (Fin n)}

structure NamesAt (root : Fin n → Fin n) (u : Fin n → Pile F)
    (j : Fin n) (L : Set (Fin n)) : Prop where
  pin : ∀ i ∈ L, savedName (u i) j.val 0 = (root i).val

theorem NamesAt.previous (b : NamesAt root u j L) (v : B.Points u L)
    (e : B.Inside s j L P) (a : k ∈ centers B.pin L) :
    NamesAt root B.old k (B.cell k) :=
  ⟨fun i m => (bottom_before v (e.subset k a m) m).symm.trans (b.pin i (e.subset k a m))⟩

structure MarkedAt (c : Stock F) (t₁ : Palette n m) (root : Fin n → Fin n)
    (α : Fin n → Fin m → Prop) (π π' : Fin n → ℤ) (M : Set (Fin n)) : Prop where
  same : ∀ i ∈ M, c.virtual i.val = c.virtual (root i).val
  direct : ∀ i ∈ M, c.virtual i.val ≠ true →
    ∃ k, t₁.role (root i) = some k ∧ c.indexOf (root i).val = k.val
  roles : ∀ i ∈ M, c.virtual i.val ≠ true → root i = i →
    ∀ k, α i k → t₁.role i = some k
  real : ∀ i ∈ M, c.virtual i.val ≠ true → i ≠ root i → t₁.honors π i (root i)
  hidden : ∀ i ∈ M, c.virtual i.val = true →
    t₁.keys.fee (Recover.Virtual.tag m i) = π' i + π' (root i)

theorem MarkedAt.assigned (b : MarkedAt c t₁ root α π π' M)
    (r : ∀ i ∈ L, c.virtual i.val ≠ true) (v : NamesAt root u j L)
    (h : L ⊆ M) : Assigned t₁ π u j L := by
  intro i a k y t
  have u : root i = k := Fin.ext ((v.pin i a).symm.trans t)
  subst k
  exact b.real i (h a) (r _ a) y

theorem MarkedAt.badge (b : MarkedAt c t₁ root α π π' M)
    (r : ∀ i ∈ L, c.virtual i.val ≠ true) (v : NamesAt root u j L)
    (h : L ⊆ M)
    (w : Badge α (unchecked F (Fin m) n) s p u j L A)
    (q : Past u π p j L) :
    Badge (fun i k => t₁.role i = some k) (unchecked F (Fin m) n) s p u j L A := by
  induction w with
  | @leaf p u j L A held other z k a t log =>
    have y := v.pin j held
    rw [savedName,ite_eq_left ((q j held).1.head.mp (z j held)).symm] at y
    exact .leaf held other z k (b.roles j (h held) (r j held) (Fin.ext y.symm) k a) t log
  | @high p u j L A B t G held other y l a e w _ parts loc ok emp back log ih =>
    refine .high held other y l a e w ?_ parts loc ok emp back log
    intro k m
    exact ih k m (fun i z => r i (w.subset _ m z)) (v.previous e w m)
      ((w.subset _ m).trans h) (q.previous e w l a m)

theorem Archived.usable (b : Archived c α γ s π z j L p u A)
    (m₀ : MarkedAt c t₁ root α π π' M)
    (wide : ¬ TwoAxes L) (r : ∀ i ∈ L, c.virtual i.val ≠ true)
    (bound : (Bands.rows γ L).card + 1 ≤ H) (v : NamesAt root u j L)
    (h : L ⊆ M) : ShortCard c t₁ γ s p u j L H A := by
  have badge := m₀.badge r v h b.tags b.history
  have y := b.tags.shelf.held
  exact ⟨wide,b.level _ y,r _ y,bound,⟨_,_,fun _ _ h => h,badge⟩,
    badge_holds badge b.history (m₀.assigned r v h) (fun _ _ h => h),b.slot⟩

/-! A retained virtual pile decompresses into a single star of the new positive length at the clipped leaf price. -/
theorem marked_full
    (q : Shelf s p u j L P) (v : Past u π p j L)
    (e : Retained c u z L) (y : ∀ i ∈ L, c.mark i.val = (u i).2.1)
    (l : ∀ i ∈ L, c.mark i.val = 1)
    (b : ∀ i ∈ L, (z i).2.2 0 = (virtualPile F i.val j.val 0).2.2 0) :
    0 < (u j).1 ∧ ∀ i ∈ L, Pile.Same (u i) (virtualPile F i.val j.val (u j).1) := by
  have h (i) (m : i ∈ L) := (y i m).symm.trans (l i m)
  constructor
  · exact Nat.pos_of_ne_zero (fun f => Nat.zero_ne_one
      (((v j q.held).1.head.mp f).symm.trans (h j q.held)))
  intro i m
  refine ⟨q.size _ m,h i m,?_⟩
  intro k a
  rw [h i m] at a
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a),
    e i m 0 (Nat.zero_lt_one.trans_eq (l i m).symm)]
  exact b i m

theorem marked_shelf (q : Shelf s p u j L P)
    (o : ∀ i, s i % 2 = 1) (y : 0 < t)
    (h : ∀ i ∈ L, Pile.Same (u i) (virtualPile F i.val j.val t)) :
    Shelf s p u j L (leaf F p s j L) := by
  let p' := stretch p j (-(t:ℤ))
  have w : stretch p' j t = p := by
    funext i
    unfold p'
    rw [stretch,stretch];split <;> ring
  have f := virtual_shelf (F:=F) q.held q.other o p' y
  rw [virtual_family p' s j L t,w] at f
  exact f.move (fun _ _ => rfl)
    (fun i m => ⟨(h i m).len.symm,(h i m).height.symm,fun _ a =>
      ((h i m).cells _ (a.trans_eq (h i m).height.symm)).symm⟩)

theorem MarkedAt.long (x₀ : MarkedAt c t₁ root α π π' M)
    (names : NamesAt root u j L) (sub : L ⊆ M)
    (q : Shelf s p u j L P) (o : ∀ i, s i % 2 = 1)
    (h : Past g π' p j L) (clip : EncodedBy c u j L g)
    (wide : ¬ TwoAxes L) (dummy : ∀ i ∈ L, c.virtual i.val = true)
    (y : c.mark j.val = (u j).2.1) (t : 0 < (u j).1)
    (f : ∀ i ∈ L, Pile.Same (u i) (virtualPile F i.val j.val (u j).1)) :
    LongCard c t₁ s p u j L := by
  have pin (i) (m : i ∈ L) : root i = j := by
    apply Fin.ext
    rw [← names.pin i m,savedName,ite_eq_right (show 0 ≠ (u i).2.1 from
      (Nat.zero_lt_one.trans_eq (f i m).height.symm).ne)]
    rw [(f i m).cells 0 (Nat.zero_lt_one.trans_eq (f i m).height.symm)]
    simp [virtualPile,Pile.add,blankPile]
  have empty (i) (m : i ∈ L) : (g i).1 = 0 := by
    rw [← (clip i m).len,clippedAt,bottomFlag,names.pin i m,pin i m,
      clipped,ite_eq_left (dummy j q.held),(f i m).height]
    rfl
  refine ⟨wide,y,dummy j q.held,?_,q.held,q.other,⟨_,t,f⟩,marked_shelf q o t f⟩
  intro i m _
  rw [x₀.hidden _ (sub m) (dummy i m),pin i m,h.leaf empty i m,h.leaf empty j q.held]

/-! Virtual leaves are impossible inside any two-axis recorded continuation. -/
theorem Fenced.marked (q : Fenced (c.levels n) (Stops c α γ s π H z) u L j)
    (a : i ∈ L) (v : c.virtual i.val = true) : 0 < (u i).2.1 := by
  cases q with
  | more b => exact Nat.zero_le _ |>.trans_lt (b i a)
  | stop m h =>
    cases h with
    | pair _ e | kept _ e => exact (e _ a v).elim
    | hidden _ _ l => exact Nat.zero_lt_one.trans_eq ((l _ a).symm.trans (m _ a))

theorem Fenced.real (q : Fenced (c.levels n) (Stops c α γ s π H z) u L j)
    (w : Shelf s p u j L P) (v : Past u π p j L) (h : TwoAxes L)
    (a : i ∈ L) : c.virtual i.val ≠ true := by
  induction w with
  | @flat p u j L P held _ empty =>
    intro b
    exact (q.marked a b).ne' ((v i a).1.head.mp (empty i a))
  | @high p u j L P B t held _ y l b pts info low _ _ ih =>
    rcases q.splitAt with ⟨_,f⟩|⟨m,_⟩
    · cases f with
      | pair _ e | kept _ e => exact e _ a
      | hidden u => exact (u h).elim
    have k := info.child i a
    have u := q.previous (m j held) held pts info k
    exact ih _ k u (v.previous pts info l b k) (by rw [h.below (info.subset _ k) (low _ k).held (low _ k).other];exact h)
      rfl

/-! The original and projected shelves descend together down to the first protected branch. -/
structure GuardedPath (c : Stock F) (α : Fin n → Fin m → Prop) (γ : Fin n → Bool)
    (s π π' : Fin n → ℤ) (root : Fin n → Fin n) (M : Set (Fin n)) (H : ℕ)
    (z : Fin n → Pile F) (d : ℕ) (p : Fin n → ℤ) (u g : Fin n → Pile F)
    (j : Fin n) (L : Set (Fin n)) : Prop where
  scope : L ⊆ M
  fence : Fenced (c.levels n) (Stops c α γ s π H z) u L j
  copy : Retained c u z L
  limit : ∀ i ∈ L, (u i).2.1 - c.mark i.val < d
  names : NamesAt root u j L
  current : Past u π p j L
  clip : EncodedBy c u j L g
  old : Past g π' p j L

theorem GuardedPath.previous (e : GuardedPath c α γ s π π' root M H z (d+1) p u g j L)
    (b : MarkedAt c t₁ root α π π' M) (above : c.mark j.val < (u j).2.1)
    (h : PlainCard B s p u j L t P) (a : k ∈ centers B.pin L) :
    GuardedPath c α γ s π π' root M H z d B.price B.old (compressedPlate c B).old k (B.cell k) := by
  have y (i) (m : i ∈ centers B.pin L) :=
    e.fence.previous above h.held h.points h.inside m
  have f := y _ a
  have active (i) (m : i ∈ centers B.pin L) : PositivePins c B.old i (B.cell i) := by
    intro j v w
    have h₁ := h.inside.subset i m v
    have y' := e.names.previous h.points h.inside m
    apply (y _ m).marked v
    rw [bottomFlag,y'.pin _ v,← b.same _ (e.scope h₁)] at w
    exact w
  obtain ⟨pts,len⟩ := compress_points h.inside h.points active e.clip
  refine ⟨(h.inside.subset _ a).trans e.scope,f,e.copy.previous h.points h.inside a f,
    ?_,e.names.previous h.points h.inside a,e.current.previous h.points h.inside h.len h.price a,
    compressed_children h.inside a,?_⟩
  · intro i v
    have u₀ := h.inside.subset k a v
    have h₀ : c.mark i.val ≤ (B.old i).2.1 := f.sealed v
    have l := e.limit _ u₀
    have r := h.points.exists_at i u₀
    rw [(h.points.from_old _ u₀).height,Pile.pop] at h₀ ⊢
    dsimp only at h₀ ⊢
    omega
  exact e.old.previous pts (compressed_inside h.inside)
    (fun i m => (len _ m).trans (h.len _ m)) h.price a

end

end NR53.Branched.Rescan.Period
