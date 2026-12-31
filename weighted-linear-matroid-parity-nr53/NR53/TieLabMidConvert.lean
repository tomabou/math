import NR53.TieLabMidExpose

/-! Reindex nonzero outputs by a signed price shift. Outputs equal to zero can have any fee and do not affect subsequent span computations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
section
open Matrix Finset Skew Skew.Hubs Front Wedge Classical
variable {F H : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {L : Set (Fin n)} {j : Fin n}
  {P Q : FamilyOut F (Fin n)} {w b u a f : ℤ}
  {x y z : Ext F (Fin n → F)} {d : Plate F n} {h : Fin n → Pile F}

def Reindexed (f : ℤ) (P Q : FamilyOut F (Fin n)) :=
  ∀ w b x y, x ≠ 0 → (Q (w+b*f) b x y ↔ P w b x y)

theorem Reindexed.flip (e : Reindexed f P Q) : Reindexed (-f) Q P := by
  intro w b x y l
  rw [← e _ _ _ _ l,show w+b*(-f)+b*f = w by ring]

theorem leaf_gauge (f : ℤ) (j : Fin n) (L : Set (Fin n)) :
    Reindexed f (leaf F p s j L) (leaf F (offset s f p) s j L) := by
  intro w b x y _
  constructor
  · rintro (⟨a,rfl,rfl,rfl⟩|⟨i,m,v,a,rfl,rfl,rfl⟩)
    · exact .inl ⟨by simpa using a,rfl,rfl,rfl⟩
    simp only [offset,add_mul] at a
    exact .inr ⟨i,m,v,by omega,rfl,rfl,rfl⟩
  rintro (⟨rfl,rfl,rfl,rfl⟩|⟨i,m,v,rfl,rfl,rfl,rfl⟩)
  · exact .inl ⟨by simp,rfl,rfl,rfl⟩
  exact .inr ⟨i,m,v,by unfold offset;ring,rfl,rfl,rfl⟩

theorem Reindexed.located (e : Reindexed f P Q) (h : Located P L) : Located Q L := by
  intro w b x y g
  by_cases t : x = 0
  · rw [t];exact .zero
  have r := (e.flip _ _ _ _ t).mpr g
  exact h r

/-! Charges add under multiplication. Hence the reindexing propagates through each product over disjoint children. -/
section
variable {P₀ Q₀ : H → FamilyOut F (Fin n)} {S : Set H}

theorem shift_join (v : Join P₀ S w b x y) (l : x ≠ 0)
    (e : ∀ k ∈ S, Reindexed f (P₀ k) (Q₀ k)) : Join Q₀ S (w+b*f) b x y := by
  induction v with
  | empty => rw [zero_mul,add_zero];exact .empty _
  | @take S k w b u a x y z t r p q ih =>
    rw [show w+u+(b+a)*f = (w+b*f)+(u+a*f) by ring]
    exact .take r ((e k r _ _ _ _ (left_ne_zero_of_mul l)).mpr p)
      (ih (right_ne_zero_of_mul l) (fun i g => e i g.1))

theorem reindexed_join (e : ∀ k ∈ S, Reindexed f (P₀ k) (Q₀ k)) :
    Reindexed f (Join P₀ S) (Join Q₀ S) := by
  intro w b x y n
  refine ⟨?_,fun a => shift_join a n e⟩
  intro a
  have q := shift_join a n (fun i g => (e i g).flip)
  rwa [show w+b*f+b*(-f) = w by ring] at q

end

/-! Choose the fees of zero outputs from the new child records. All nonzero tight directions and their span remain unchanged. -/
def translated (P : FamilyOut F (Fin n)) (f : ℤ) (U : ℤ → Prop) : FamilyOut F (Fin n) :=
  fun w b x y => if x = 0 then U w ∧ b = 0 ∧ y = 0 else P (w-b*f) b x y

theorem translated_exact (P : FamilyOut F (Fin n)) (f : ℤ) (U : ℤ → Prop) :
    Reindexed f P (translated P f U) := by
  intro w b x y h
  simp [translated,h]

theorem translated_real (v : Realizes p s P (stars F j L)) (f : ℤ) (U : ℤ → Prop) :
    Realizes (offset s f p) s (translated P f U) (stars F j L) := by
  refine ⟨?_,?_,?_⟩
  · simpa [translated] using v.empty
  · intro w b x y g
    unfold translated at g
    split at g
    next t =>
      rw [t,g.2.2,g.2.1]
      exact ⟨.zero,rfl⟩
    obtain ⟨m,a⟩ := v.bound g
    exact ⟨by simpa using offset_exposure f m,a⟩
  rw [← v.span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro y ⟨w,b,x,g⟩
    unfold translated at g
    split at g
    · rw [g.2.2];exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨_,_,_,g⟩
  rintro y ⟨w,b,x,g⟩
  by_cases e : x = 0
  · subst x
    rw [zero_tight (v.bound g).1]
    exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨_,_,_,(translated_exact P f U w b x y e).mpr g⟩

/-! Full child and parent records with the same nonzero output agree in charge, even though the stored relation mentions only the fee. -/
section
variable {G : Fin n → FamilyOut F (Fin n)}

def restate (d : Plate F n) (s : Fin n → ℤ) (f : ℤ) (G : Fin n → FamilyOut F (Fin n)) :
    Plate F n := {d with price := offset s f d.price, parts := G}

def nullFees (d : Plate F n) (L : Set (Fin n)) (j : Fin n)
    (G : Fin n → FamilyOut F (Fin n)) (w : ℤ) :=
  ∃ z, Wedge.Raw (Join G (centers d.pin L)) w z ∧ d.expose j z = 0

structure Adjustable (d : Plate F n) (s : Fin n → ℤ) (j : Fin n) (L : Set (Fin n))
    (P : FamilyOut F (Fin n)) : Prop where
  detail : d.Inside s j L P
  present : Realizes (stretch d.price j 1) s P (stars F j L)
  children : ∀ k ∈ centers d.pin L, Realizes d.price s (d.parts k) (stars F k (d.cell k))
  place : ∀ k ∈ centers d.pin L, Located (d.parts k) (d.cell k)

theorem Adjustable.grade (v : Adjustable d s j L P)
    (q : Join d.parts (centers d.pin L) w b z y)
    {m : Ext F (Fin n → F)} (t : P w a (d.expose j z) m) (u : d.expose j z ≠ 0) : b = a := by
  have l : OnAxes L z :=
    q.place fun k r _ _ _ _ c => (v.place k r c).more (v.detail.subset k r)
  exact one_charge (expose_charge v.detail l (q.bound v.children).1) (v.present.bound t).1 u

/-! Match raw images in both directions. Fees carried by zero outputs are taken from the shifted child relation itself. -/
theorem Adjustable.related (v : Adjustable d s j L P)
    (e : ∀ k ∈ centers d.pin L, Reindexed f (d.parts k) (G k)) :
    Related (Join G (centers d.pin L)) (translated P f (nullFees d L j G)) (d.expose j) := by
  have t := reindexed_join e
  intro w x
  by_cases h : x = 0
  · subst x
    constructor
    · rintro ⟨b,y,g⟩
      rw [translated,ite_eq_left rfl] at g
      exact g.1
    intro g
    exact ⟨0,0,by rw [translated,ite_eq_left rfl]; exact ⟨g,rfl,rfl⟩⟩
  constructor
  · rintro ⟨b,y,g⟩
    rw [translated,ite_eq_right h] at g
    obtain ⟨z,⟨a,m,l⟩,rfl⟩ := (v.detail.raw _ _).mp ⟨_,_,g⟩
    have nz : z ≠ 0 := by rintro rfl;exact h (by simp [Plate.expose])
    have e := (t _ _ _ _ nz).mpr l
    rw [v.grade l g h,sub_add_cancel] at e
    exact ⟨z,⟨_,_,e⟩,rfl⟩
  rintro ⟨z,⟨a,m,l⟩,rfl⟩
  have nz : z ≠ 0 := by rintro rfl;exact h (by simp [Plate.expose])
  have c := (t.flip _ _ _ _ nz).mpr l
  obtain ⟨b,y,g⟩ := (v.detail.raw _ _).mpr ⟨z,⟨_,_,c⟩,rfl⟩
  refine ⟨b,y,?_⟩
  obtain rfl := v.grade c g h
  rw [translated,ite_eq_right h,sub_eq_add_neg,← mul_neg]
  exact g

/-! Each plate retains its labels and stored matrix under the signed change of prices. -/
theorem Adjustable.inside (v : Adjustable d s j L P)
    (e : ∀ k ∈ centers d.pin L, Reindexed f (d.parts k) (G k)) :
    (restate d s f G).Inside s j L (translated P f (nullFees d L j G)) := by
  refine ⟨v.detail.child,v.detail.subset,v.detail.pinned,?_,v.detail.distinct,?_,v.related e⟩
  · intro i l h
    obtain ⟨m,q⟩ := v.detail.price i l h
    exact ⟨add_le_add m (le_of_eq (congrArg (· * f) q)),q⟩
  intro i l k r h
  obtain ⟨m,q⟩ := v.detail.legal i l k r h
  have u : s i * f + s k * f = 0 := by rw [← add_mul,q,zero_mul]
  exact ⟨show 0 ≤ d.price i+s i*f+(d.price k+s k*f) by omega,q⟩

/-! The signed shift is a change of prices alone. It requires no rearrangement of the physical stacks and no traversal of hidden branches. -/
theorem shelf_gauge (m : Front.Shelf s p h j L P) (odd : ∀ i, s i % 2 = 1) (f : ℤ) :
    ∃ Q, Front.Shelf s (offset s f p) h j L Q ∧ Reindexed f P Q := by
  induction m with
  | flat a b c g =>
    rw [g]
    exact ⟨_,.flat a b c rfl,leaf_gauge _ _ _⟩
  | @high p h j L P d a v l u size eq pts info lower loc g ih =>
    choose! G m e using ih
    have now : Adjustable d s j L P := by
      refine ⟨info,?_,fun k b => (lower k b).real odd,fun k b => (lower k b).place⟩
      simpa using g 1 (by decide)
    have w := translated_exact P f (nullFees d L j G)
    refine ⟨_,.high (d:=restate d s f G) v l u size ?_ ?_ (now.inside e) m
      (w.located loc) ?_,w⟩
    · intro i b
      change offset s f p i = stretch (offset s f d.price) j a i
      rw [← offset_stretch,offset,eq i b];rfl
    · exact ⟨pts.exists_at,pts.from_old,pts.head,pts.coeff,pts.entry⟩
    intro t b
    have q := translated_real (g t b) f (nullFees d L j G)
    rw [offset_stretch] at q
    exact q

end

end

/-! Use independent price offsets in different groups. The same offset is added to a leaf and its exposed price. -/
section
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {w : Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k l : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}

def gauge (s f p : Fin n → ℤ) (i : Fin n) := p i + s i * f i

theorem gauge_inv (s f p : Fin n → ℤ) : gauge s (-f) (gauge s f p) = p := by
  ext i
  simp [gauge]

theorem gauge_leaf (s f p : Fin n → ℤ) :
    startPrices h l (gauge s f p) = gauge s f (startPrices h l p) := by
  ext i
  simp only [startPrices,originalPrice,gauge]
  omega

theorem gauge_tint (a : ∀ i, s i % 2 = 1) (b : f i = f j)
    (c : tint (p i) = tint (p j)) : tint (gauge s f p i) = tint (gauge s f p j) := by
  apply Fin.ext
  have u := congrArg Fin.val c
  simp only [gauge,tint] at u ⊢
  rw [Int.add_emod,Int.add_emod (p j),Int.mul_emod,Int.mul_emod (s j),a,a,b]
  omega

theorem gauge_loaded (m : Loaded A s p h P₀) (a : ∀ i, s i % 2 = 1) (b : Groups f A) :
    ∃ T, Loaded A s (gauge s f p) h T := by
  choose T g e using fun k => shelf_gauge (m k) a (f (A.hub k))
  refine ⟨T,fun k => (g k).move ?_ (fun _ _ => Pile.Same.refl _)⟩
  intro i v
  rw [offset,gauge,b i (A.hub k) ((show A.ofAxis i = k from v).trans (A.own k).symm)]

/-! Replacing entries outside a group leaves the physical trees confined to that group unchanged. -/
theorem tree_local (t : Phys.Tree J root h i L y) (a : ∀ i ∈ L, ∀ j ∈ L, J i j = K i j) :
    Phys.Tree K root h i L y := by
  induction t with
  | leaf l b v r u =>
    exact .leaf l b v (fun i p j q => (a i p j q).symm.trans (r i p j q)) u
  | node l c p g _ m s ih =>
    exact .node l c p g (fun k v => ih k v (fun i g j e => a i (p k v g) j (p k v e)))
      (fun i b j e n => (a i b j e).symm.trans (m i b j e n)) s

theorem local_change (b : LocalMap q M) (a : AgreesOn q K J) :
    AgreesOn q (Uncut.change K M) (Uncut.change J M) := by
  intro i j e
  change M (axis F i) ⬝ᵥ K *ᵥ M (axis F j) = M (axis F i) ⬝ᵥ J *ᵥ M (axis F j)
  apply (b i).pairing (M:=LinearMap.id) (b j)
  intro k v l t
  change K k l = axis F k ⬝ᵥ J *ᵥ axis F l
  rw [axis_dot]
  exact (a _ _ ((show q k = q i from v).trans (e.trans (show q l = q j from t).symm))).trans
    (dot_axis _ _).symm

/-! A full board between parallel sweeps includes hidden entries under the current roots. Price feasibility is imposed at the next cut. -/
section

structure Panel (A : Hubs B H) (root : Fin n → Fin n) (s p : Fin n → ℤ)
    (h : Fin n → Pile F) (K : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  alt : Alt K
  inject : Function.Injective M
  trees : ∀ i, Wedge.home A i = i →
    Phys.Tree (Uncut.change K M) root h i {j | Wedge.home A j = i} (fun x => M (axis F x))
  shelves : ∃ P₀, Loaded A s p h P₀
  valid : ∀ i, TrueDepth (h i)
  parity : ∀ i, tint (p (Wedge.home A i)) = tint (p i)

namespace Panel
variable (b : Panel A root s p h K M)
include b

theorem local_map (v : Groups q A) : LocalMap q M := by
  intro i
  have t := (b.trees _ (show Wedge.home A (Wedge.home A i) = Wedge.home A i by
    simp [Wedge.home,A.own])).local_row i rfl
  exact t.widen (fun k u => v _ _ ((home_iff A ..).mp u))

theorem retable (v : Groups q A) (r : AgreesOn q K J) (a : Alt J) :
    Panel A root s p h J M := by
  refine ⟨a,b.inject,fun i l => tree_local (b.trees i l) ?_,b.shelves,b.valid,b.parity⟩
  intro j c k d
  exact local_change (b.local_map v) r _ _ (v _ _ ((home_iff A ..).mp
    ((show Wedge.home A j = i from c).trans (show Wedge.home A k = i from d).symm)))

end Panel

end

/-! Build panels directly from the execution invariant, and translate their prices without modifying the stored stack data. -/
namespace Panel

theorem ready (a : Stacked A z P₀)
    (v : Uncut J root (piles n z) (Wedge.home A) B.B C M)
    (b : Alt C) (g : ∀ i, TrueDepth (piles n z i)) :
    Panel A root (Front.paint n z.1.1) (evalAt n z.1.1.1.2) (piles n z) C M := by
  refine ⟨b,v.inject,?_,⟨_,a.saved⟩,g,a.root.same⟩
  have e : Uncut.change C M = J := by ext i j; exact (v.all i j).symm
  rw [e]
  exact v.chart.trees

theorem shift (b : Panel A root s p h K M) (odd : ∀ i, s i % 2 = 1) (v : Groups f A) :
    Panel A root s (gauge s f p) h K M := by
  obtain ⟨_,e⟩ := b.shelves
  exact ⟨b.alt,b.inject,b.trees,gauge_loaded e odd v,b.valid,
    fun i => gauge_tint odd (v _ _ (A.own _)) (b.parity i)⟩

theorem unshift (b : Panel A root s (gauge s f p) h K M)
    (odd : ∀ i, s i % 2 = 1) (v : Groups f A) :
    Panel A root s p h K M := by
  have u := b.shift (f:=-f) odd (fun i j t => congrArg Neg.neg (v i j t))
  rwa [gauge_inv] at u

end Panel

/-! The exterior mask discards only the contacts below each visible root. Other blocks of the full board can be replaced before or after a sweep. -/
section

namespace Panel
variable (b : Panel A root s p h K M)
include b

theorem exterior :
    Uncut (Uncut.change K M) root h (Wedge.home A) (Repair.mask A K) K M := by
  refine ⟨⟨fun i => by simp [Wedge.home,A.own],b.trees,?_⟩,b.inject,fun i j => rfl⟩
  intro i j d
  have u := b.local_map (q:=A.ofAxis) (fun _ _ => id)
  apply (u i).local_eq (u j)
  intro k r l v
  have m : A.ofAxis k ≠ A.ofAxis l := by
    intro t
    exact d ((home_iff A ..).mpr
      ((show A.ofAxis k = A.ofAxis i from r).symm.trans
        (t.trans (show A.ofAxis l = A.ofAxis j from v))))
  rw [Repair.mask,Matrix.of_apply,ite_eq_right m]

theorem restrict (v : Groups q A) : Panel A root s p h (onChildren q K) M :=
  b.retable v (fun _ _ e => (onChildren_same e).symm) (onChildren_alt q b.alt)

end Panel

theorem onChildren_local (K : Matrix (Fin n) (Fin n) F) (q : Fin n → Y) :
    Internal q (onChildren q K) := by
  intro i j t
  by_contra d
  exact t (onChildren_diff d)

end

/-! The executed sweep preserves the sum on each pair for arbitrary start prices, including prices in the translated coordinate system. -/
theorem pair_cost (j : Walk A z P₀ z')
    (v : Uncut J (Recording.label τ) (piles n z) (Wedge.home A) B.B C M)
    (d : ∀ i, TrueDepth (piles n z i)) (k : X) :
    leafPrice n z' (τ.fst k) + leafPrice n z' (τ.snd k) =
      leafPrice n z (τ.fst k) + leafPrice n z (τ.snd k) := by
  induction j generalizing C M with
  | stop _ _ => rfl
  | @step U H _ B A z y P₀ w _ ih =>
    obtain ⟨_,u,_⟩ := event w v
    have e := Recording.pair_sum (t:=elapsed z) w.guide v.chart w.state.saved d k
    rw [ih u (StepView.next_depth w d),StepView.quote w,StepView.quote w,add_add_add_comm,e,add_zero]

theorem walk_depth (j : Walk A z P₀ z') (d : ∀ i, TrueDepth (piles n z i)) :
    ∀ i, TrueDepth (piles n z' i) := by
  induction j with
  | stop => exact d
  | step w _ ih => exact ih (StepView.next_depth w d)

/-! A comparison of two payments is unchanged when the common price offset is removed at both ends. -/
theorem fee_gauge (e : evalAt n z.1.1.1.2 = gauge s f p) (g : currentPin n z = l) :
    leafPrice n z = gauge s f (startPrices (piles n z) l p) := by
  rw [leafPrice,e,g,gauge_leaf]

theorem toll_gauge (e : leafPrice n z = gauge s f p)
    (g : leafPrice n z' = gauge s f P) (v : Tolls τ p)
    (a : ∀ k, leafPrice n z' (τ.fst k) + leafPrice n z' (τ.snd k) =
      leafPrice n z (τ.fst k) + leafPrice n z (τ.snd k)) : Tolls τ P := by
  intro k
  have r := a k
  rw [e,g] at r
  simp only [gauge] at r
  rw [← v k]
  omega

theorem spent_gauge (e : leafPrice n z = gauge s f p)
    (g : leafPrice n z' = gauge s f P) (a : Spent i z z' u) :
    |P i-p i| + (Repair.length (piles n z' i):ℤ) ≤ Repair.length (piles n z i) + u := by
  rw [Spent,e,g,gauge,gauge,add_sub_add_right_eq_sub] at a
  exact a

end

end NR53.Repair.Actual.Middle
