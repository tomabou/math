import NR53.InitLabPeriodCasting

/-! A postorder interval records the leaf classes, top partition, alternating matrix, and selected axes of every tagged answer. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}

section

def Paper (w : Casting n m) (c : Stock F) (a : Fin n → Fin n)
    (π p s : Fin n → ℤ) (L : Set (Fin n)) (A : Tagged F (Fin n) (Fin (m+n)))
    (C : Matrix (Fin n) (Fin n) F) (f : Fin n → Fin n → F)
    (b₀ b₁ : Replace.Packet F) :=
  Prefix b₀ b₁ ∧ ∃ (X : Upper (Fin n)) (P : FamilyOut F (Fin n)) (A₀ : Op),
    b₀.1 + X.nodes = b₁.1 ∧ X.zone = L ∧ Markers w c π s X ∧
    (∀ i j, X.full.together i j → a i = a j) ∧
    (∀ i ∈ L, ∀ j ∈ L, a i = a j → X.full.together i j) ∧
    (∀ v, Prefix b₁ v → Upper.Kept (Branched.orderTag n v).Known false b₀.1 X w.root π p s P A₀) ∧
    Parallel P (Recover.forget A) ∧ Samples L A₀ f C ∧ Explains w.atom L A₀ A

namespace Paper

theorem change (g : Paper w c a π p s L A C f b₀ b₁)
    (r : ∀ i ∈ L, ∀ j ∈ L, C i j = D i j) :
    Paper w c a π p s L A D f b₀ b₁ := by
  obtain ⟨l,α,Q,A₀,d,e,h,m,in₀,j,t,x,y⟩ := g
  refine ⟨l,α,Q,A₀,d,e,h,m,in₀,j,t,⟨x.axis_at,?_⟩,y⟩
  intro i b j c
  rw [← r _ b _ c,x.pair_at _ b _ c]

theorem merge {R : Tagged F (Fin n) (Fin (m+n))}
    (g : Paper w c a π p s L A C f b₀ b₁)
    (r : Paper w c a π p s M A' C f b₁ b₂) (e : Disjoint L M)
    (away : ∀ i ∈ L, ∀ j ∈ M, a i ≠ a j)
    (h₀ : ∀ i ∈ L, ∀ j ∈ M, C i j = 0) (h₁ : ∀ i ∈ M, ∀ j ∈ L, C i j = 0)
    (link : Parallel (Spin.combine (Recover.forget A) (Recover.forget A')) (Recover.forget R))
    (emit : ∀ B D : Op, Confined B L → Confined D M →
      Explains w.atom L B A → Explains w.atom M D A' →
      Explains w.atom (L ∪ M) (B.trans D) R) :
    Paper w c a π p s (L ∪ M) R C f b₀ b₂ := by
  obtain ⟨l,X,P,A₀,d,rfl,h,m,in₀,j,t,x,u⟩ := g
  obtain ⟨l',Y,P',A₁,d',rfl,h',m',in₁,j',t',x',u'⟩ := r
  have f₀ := (j b₁ (.refl _)).taped.built.confined
  have f₁ := (j' b₂ (.refl _)).taped.built.confined
  refine ⟨l.trans l',.merge X Y,Spin.combine P P',A₀.trans A₁,?_,rfl,h.link h',?_,?_,?_,?_,
    x.join x' f₀ f₁ e h₀ h₁,emit _ _ f₀ f₁ u u'⟩
  · rw [Upper.nodes,← Nat.add_assoc,d,d']
  · intro i j v
    exact Or.elim v (m i j) (m' i j)
  · rintro i (g|g) j (b|b) eq
    · exact Or.inl (in₀ _ g _ b eq)
    · exact (away _ g _ b eq).elim
    · exact (away _ b _ g eq.symm).elim
    · exact Or.inr (in₁ _ g _ b eq)
  · intro v t₀
    exact .merge (j _ (l'.trans t₀)) (d.symm ▸ j' _ t₀) e
  intro b x
  exact (t.combine t' b x).trans (link b x)

end Paper

end

/-! Joining the first tagged cell to the remaining interval preserves its real and virtual query semantics. -/
namespace Paper

theorem blank : Paper w c a π p s ∅ (Use Q ∅) C f b₀ b₀ := by
  refine ⟨.refl _,.real .void,neutral F (Fin n),LinearEquiv.refl _ _,rfl,rfl,.clear,
    fun _ _ t => False.elim t,fun _ t => False.elim t,fun _ _ => .real .void,?_,
    Samples.flat (by simp) (by simp),.empty (confined_id _ _)⟩
  rw [forget_use]
  intro w x
  constructor
  · rintro ⟨_,_,rfl,_,rfl,_⟩
    exact ⟨_,_,.empty _⟩
  · rintro ⟨_,_,g⟩
    cases g with
    | empty => exact ⟨0,1,rfl,rfl,rfl,rfl⟩
    | take m => exact False.elim m

theorem next (o : ∀ i, s i % 2 = 1) (l : j ∈ S)
    (v : ∀ i ∈ S, Sketch c t₁ s p g i (part a i) (Q i))
    (pins : RealPins c t₁)
    (u : Paper w c a π p s (part a j) (Q j) C f b₀ b₁)
    (r : Paper w c a π p s (a ⁻¹' (S \ {j})) (Use Q (S \ {j})) (blocked a C) f b₁ b₂) :
    Paper w c a π p s (a ⁻¹' S) (Use Q S) (blocked a C) f b₀ b₂ := by
  have h : Paper w c a π p s (part a j) (Q j) (blocked a C) f b₀ b₁ := by
    apply u.change
    intro i m k d
    exact (ite_eq_left (show a i = a k from Eq.trans m (Eq.symm d))).symm
  have away (i) (m : i ∈ part a j) (k) (b : k ∈ a ⁻¹' (S \ {j})) : a i ≠ a k :=
    fun t => b.2 (t.symm.trans m)
  have d : Disjoint (part a j) (a ⁻¹' (S \ {j})) :=
    Set.disjoint_left.mpr (fun _ f g => away _ f _ g rfl)
  have e : a ⁻¹' S = part a j ∪ a ⁻¹' (S \ {j}) := by
    ext i
    change a i ∈ S ↔ a i = j ∨ a i ∈ S ∧ a i ≠ j
    by_cases t : a i = j <;> simp [t,l]
  have y (i) (m : i ∈ S) := (v _ m).shelf pins
  rw [e]
  refine h.merge r d away (fun _ m _ t => ite_eq_right (away _ m _ t))
    (fun _ m _ t => ite_eq_right (away _ t _ m).symm) ?_ ?_
  · rw [forget_use,forget_use]
    exact parallel_child (G:=fun i => Recover.forget (Q i)) o ((y _ l).real o) l
  intro A₀ A₁ h₀ h₁ v₀ v₁
  have e₁ : {j} ∪ (S \ {j}) = S := by grind
  have q := Explains.fork h₀ h₁ d (Explains.singleton v₀ (v j l).empty)
    v₁ (by grind) (by rw [e₁];exact BundleTags.Commutes.shelves y o)
  rwa [e₁] at q

/-! Real leaves use one actual tag whose expansion is exactly their two axes. -/
theorem real {id : Fin m} (m : Casts w c t₁ π s) (o : ∀ i, s i % 2 = 1)
    (fix : w.root j = j) (g₀ : ∀ i ∈ L, a i = j) (tree : Phys.Tree C w.root g j L f) (q : Past g π p j L)
    (e : ∃ i ∈ L, i ≠ j) (b : ∀ i ∈ L, (g i).2.1 = 0) (r : t₁.role j = some id) :
    Paper w c a π p s L (ordinary F p s j L (id.castAdd n)) C f b₀ b₀ := by
  have l := q.leaf (fun _ t => (q _ t).1.head.mpr (b _ t))
  cases tree with
  | node h _ _ t => exact ((t.exists_at j h).ne' (b _ h)).elim
  | leaf h t _ z v =>
    simp only [fix] at t
    obtain ⟨i,k,d⟩ := e
    obtain ⟨labels,uniform,fees⟩ := m.pair j id r i ((t i).mp k) d
    have left : part w.root j = L := Set.ext (fun i => (t i).symm)
    have y : L = {j,i} := by
      ext x
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      exact ⟨fun b => labels.2.2 _ ((t x).mp b),fun a => a.elim
        (fun v => v.symm ▸ h) (fun v => v.symm ▸ k)⟩
    subst y
    have info : Markers w c π s (.real (.pair j i)) := by
      refine ⟨uniform,labels,fees,True.intro,True.intro,?_⟩
      intro x
      refine iff_of_false (fun h => h) ?_
      rintro ⟨u,f⟩
      apply m.real _ _ r
      rw [m.marks x,(t x).mp u] at f
      exact f
    refine ⟨.refl _,.real (.pair j i),leaf F p s j {j,i},LinearEquiv.refl _ _,rfl,rfl,info,
      fun _ _ v => (g₀ _ v.1).trans (g₀ _ v.2).symm,
      fun _ x _ y _ => ⟨x,y⟩,fun _ _ => .real (.pair d l o),?_,Samples.flat v z,
      Explains.pair h ?_⟩
    · rw [forget_ordinary]
      exact fun _ _ => Iff.rfl
    intro x e u
    have f : x = i := (labels.2.2 x ((t x).mp e)).resolve_left u
    rw [f,m.realAtom _ _ r,left,Set.pair_comm]

/-! Every positive virtual leaf is kept without extending the packet and returns precisely an anchor and a distinct axis. -/
theorem virtual (cfg : Casts w c t₁ π s) (o : ∀ i, s i % 2 = 1)
    (fix : w.root j = j) (g₀ : ∀ i ∈ L, a i = j) (tree : Phys.Tree C w.root g j L f) (q : Past g π p j L)
    (b : ∀ i ∈ L, (g i).2.1 = 0) (r : LongCard c t₁ s p u j L) :
    Paper w c a π p s L (Recover.Virtual.tagged F m p s j L) C f b₀ b₀ := by
  have l := q.leaf (fun _ t => (q _ t).1.head.mpr (b _ t))
  cases tree with
  | node h _ _ t => exact ((t.exists_at j h).ne' (b _ h)).elim
  | leaf h t _ z v =>
    simp only [fix] at t
    have a₀ := fix
    obtain ⟨e,y⟩ := cfg.cutShape j r.dummy
    rw [a₀] at e
    have left : part w.root j = L := Set.ext (fun i => (t i).symm)
    have e₀ := e.trans left
    have flag (i) (h : i ∈ L) : c.virtual i.val = true := by
      rw [cfg.marks i,(t i).mp h,r.dummy]
    have info : Markers w c π s (.cut (w.duration j) (w.shape j)) := by
      obtain ⟨live,parity,lasts⟩ := cfg.cutSide j r.dummy a₀
      rw [left] at live parity lasts
      refine ⟨True.intro,?_,?_,?_,?_,?_⟩
      · intro i h
        refine ⟨rfl,fun k => ?_⟩
        rw [e₀] at h ⊢
        rw [(t i).mp h]
        exact t k
      · refine ⟨?_,?_,?_⟩
        · rwa [e₀]
        · rwa [e₀]
        rw [e₀]
        intro i u
        by_cases c : j = i
        · rw [← c];exact r.other
        exact ⟨j,h,c⟩
      · intro i u
        rw [e₀] at u ⊢
        rw [(t i).mp u]
        exact lasts _ u
      · exact ⟨j,e₀.symm ▸ h,a₀,rfl,rfl⟩
      intro i
      exact ⟨fun x => ⟨x,flag i (e₀ ▸ x)⟩,And.left⟩
    refine ⟨.refl _,.cut (w.duration j) (w.shape j),leaf F p s j (w.shape j).zone,
      LinearEquiv.refl _ _,rfl,e₀,info,?_,?_,?_,?_,Samples.flat v z,Explains.virtual h ?_⟩
    · intro i k u
      exact (g₀ _ (e₀ ▸ u.1)).trans (g₀ _ (e₀ ▸ u.2)).symm
    · intro i h k v e
      exact ⟨e₀.symm ▸ h,e₀.symm ▸ v⟩
    · intro a b
      exact .cut (by exact_mod_cast y) (e₀.symm ▸ h)
        (fun i u => (t i).mp (e₀ ▸ u)) (fun i u => l i (e₀ ▸ u)) o
    · rw [Recover.Virtual.forget_tagged,e₀]
      exact fun _ _ => Iff.rfl
    intro i u _
    rw [cfg.cutAtom _ (flag _ u),(t i).mp u]

end Paper

/-! A forest of zero-height leaves costs no new packet records and keeps all possible selected supports. -/
theorem Paper.quiet (cfg : Casts w c t₁ π s) (o : ∀ i, s i % 2 = 1)
    (v : ∀ j ∈ S, Sketch c t₁ s p g j (part a j) (Q j))
    (t : ∀ j ∈ S, Phys.Tree C w.root g j (part a j) f)
    (roots : ∀ j ∈ S, ∀ i ∈ part a j, savedName (g i) j.val 0 = (w.root i).val)
    (q : ∀ j ∈ S, Past g π p j (part a j))
    (e : ∀ i, a i ∈ S → (g i).2.1 = 0) :
    Paper w c a π p s (a ⁻¹' S) (Use Q S) (blocked a C) f b₀ b₀ := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => exact Paper.blank
  | @insert i S b _ ih =>
    have l := Set.mem_insert i S
    apply Paper.next o l v cfg.real
    · have h := t _ l
      have y := q _ l
      generalize eq : Q i = A
      have u := v i l
      rw [eq] at u
      have fix : w.root i = i := by
        have p := (u.shelf cfg.real).held
        have q := roots i l i p
        rw [savedName,ite_eq_left (e i (by rw [show a i = i from p];exact l)).symm] at q
        exact Fin.ext q.symm
      cases u.picture cfg.real with
      | pair _ d z r => exact Paper.real cfg o fix (fun _ m => m) h y d z r
      | cut z r => exact Paper.virtual cfg o fix (fun _ m => m) h y z r
      | node m _ _ _ a₁ =>
        exact False.elim ((a₁.exists_at _ m).ne' (e i (by rw [show a i = i from m];exact l)))
    · rw [Set.insert_sdiff_self_of_notMem b]
      have y {j} (h : j ∈ S) := Set.mem_insert_of_mem i h
      exact ih (fun _ h => v _ (y h)) (fun _ h => t _ (y h)) (fun _ h => roots _ (y h)) (fun _ h => q _ (y h))
        (fun _ h => e _ (y h))

/-! Replacing children with the matching tagged families keeps the full image of the recorded local exposure map. -/
theorem join_replace {S : Set G} {H K : G → FamilyOut F (Fin n)}
    {w b : ℤ} (u : Join H S w b x y)
    (e : ∀ i ∈ S, H i = K i) : Join K S w b x y := by
  induction u with
  | empty => exact .empty _
  | take a g _ ih =>
    rw [e _ a] at g
    exact .take a g (ih (fun i h => e _ h.1))

theorem same_parts (e : ∀ k ∈ centers B.pin L, Recover.forget (Q k) = B.parts k) :
    Recover.forget (Use Q (centers B.pin L)) = Join B.parts (centers B.pin L) := by
  rw [forget_use]
  funext w b x y
  exact propext ⟨fun u => join_replace u e, fun u => join_replace u (fun _ t => (e _ t).symm)⟩

theorem same_local (loc : Located P' L) (v : Parallel P' (Join B.parts (centers B.pin L)))
    (u : B.Inside s j L P) :
    Related P' P (Spin.single j (vector j B L) (wall B L)) := by
  intro w x
  rw [u.raw w x]
  apply exists_congr
  intro y
  rw [← v w y]
  apply and_congr_right
  rintro ⟨_,_,e⟩
  rw [Phys.Reader.expose (loc e)]

end NR53.Branched.Rescan.Period
