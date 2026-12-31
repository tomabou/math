import NR53.TieLabMask
import NR53.CollectRoot

/-! A record of the existing Collect scan that also remembers the converse incidence of axes at the top. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.ByOwner
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}

section

def Journal (root a : Fin n → Fin n) (π p s : Fin n → ℤ) (L : Set (Fin n))
    (P : FamilyOut F (Fin n)) (A : Matrix (Fin n) (Fin n) F) (u : Fin n → Fin n → F)
    (b₀ b₁ : Replace.Packet F) :=
  Prefix b₀ b₁ ∧ ∃ (α : Spin.Structure (Fin n)) (Q : FamilyOut F (Fin n)) (A₀ : Op),
    b₀.1 + α.nodes = b₁.1 ∧ α.zone = L ∧ respects root α ∧
    (∀ i j, α.together i j → a i = a j) ∧
    (∀ i ∈ L, ∀ j ∈ L, a i = a j → α.together i j) ∧
    (∀ w, Prefix b₁ w → Kept (Branched.orderTag n w).Known false b₀.1 α π p s Q A₀) ∧
    Parallel Q P ∧ Samples L A₀ u A

namespace Journal

theorem change (g : Journal root a π p s L P A u b₀ b₁)
    (r : ∀ i ∈ L, ∀ j ∈ L, A i j = B i j) :
    Journal root a π p s L P B u b₀ b₁ := by
  obtain ⟨l,α,Q,A₀,d,e,h,m,in₀,j,t,x⟩ := g
  refine ⟨l,α,Q,A₀,d,e,h,m,in₀,j,t,x.axis_at,?_⟩
  intro i b j c
  rw [← r _ b _ c,x.pair_at _ b _ c]

theorem parallel (g : Journal root a π p s L P A u b₀ b₁) (e : Parallel P Q) :
    Journal root a π p s L Q A u b₀ b₁ := by
  obtain ⟨l,α,U,A₀,d,n,h,m,in₀,j,t,x⟩ := g
  exact ⟨l,α,U,A₀,d,n,h,m,in₀,j,fun w x => (t w x).trans (e w x),x⟩

theorem merge (g : Journal root a π p s L P A u b₀ b₁)
    (r : Journal root a π p s G Q A u b₁ b₂) (e : Disjoint L G)
    (away : ∀ i ∈ L, ∀ j ∈ G, a i ≠ a j)
    (f : ∀ i ∈ L, ∀ j ∈ G, A i j = 0) (k : ∀ i ∈ G, ∀ j ∈ L, A i j = 0) :
    Journal root a π p s (L ∪ G) (Spin.combine P Q) A u b₀ b₂ := by
  obtain ⟨l,α,U,A₀,d,rfl,h,m,in₀,j,t,x⟩ := g
  obtain ⟨l',β,V',A₁,d',rfl,h',m',in₁,j',t',x'⟩ := r
  refine ⟨l.trans l',.merge α β,_,A₀.trans A₁,?_,rfl,And.intro h h',?_,?_,?_,t.combine t',?_⟩
  · rw [Structure.nodes,← Nat.add_assoc,d,d']
  · intro i j v
    exact Or.elim v (m i j) (m' i j)
  · rintro i (g|g) j (b|b) eq
    · exact Or.inl (in₀ _ g _ b eq)
    · exact (away _ g _ b eq).elim
    · exact (away _ b _ g eq.symm).elim
    · exact Or.inr (in₁ _ g _ b eq)
  · intro w v
    exact .merge (j _ (l'.trans v)) (d.symm ▸ j' _ v) e
  · exact x.join x' (j b₁ (.refl _)).taped.built.confined
      (j' b₂ (.refl _)).taped.built.confined e f k

end Journal

end

/-! In the top-level merge, equal owners must lie in the same operand. -/
namespace Journal

theorem blank : Journal root a π p s ∅ (Join T ∅) A u b₀ b₀ := by
  refine ⟨.refl _,.void,neutral F (Fin n),LinearEquiv.refl _ _,rfl,rfl,trivial,fun _ _ v =>
    False.elim v,fun _ h => h.elim,fun _ _ => .void,?_,Samples.flat (by simp) (by simp)⟩
  intro w x
  constructor
  · rintro ⟨_,_,rfl,_,rfl,_⟩
    exact ⟨_,_,.empty _⟩
  · rintro ⟨_,_,g⟩
    cases g with
    | empty => exact ⟨0,1,rfl,rfl,rfl,rfl⟩
    | take m => exact False.elim m

theorem next (o : ∀ i, s i % 2 = 1) (l : j ∈ S)
    (v : Realizes p s (T j) (stars F j (part a j)))
    (g : Journal root a π p s (part a j) (T j) A u b₀ b₁)
    (r : Journal root a π p s (a ⁻¹' (S \ {j})) (Join T (S \ {j})) (blocked a A) u b₁ b₂) :
    Journal root a π p s (a ⁻¹' S) (Join T S) (blocked a A) u b₀ b₂ := by
  have h : Journal root a π p s (part a j) (T j) (blocked a A) u b₀ b₁ := by
    apply g.change
    intro i m k d
    exact (ite_eq_left (show a i = a k from Eq.trans m (Eq.symm d))).symm
  have w (i) (m : i ∈ part a j) (k) (u : k ∈ a ⁻¹' (S \ {j})) : a i ≠ a k :=
    fun t => u.2 (t.symm.trans m)
  have d : Disjoint (part a j) (a ⁻¹' (S \ {j})) :=
    Set.disjoint_left.mpr (fun _ f g => w _ f _ g rfl)
  have e : a ⁻¹' S = part a j ∪ a ⁻¹' (S \ {j}) := by
    ext i
    change a i ∈ S ↔ a i = j ∨ a i ∈ S ∧ a i ≠ j
    by_cases t : a i = j <;> simp [t,l]
  rw [e]
  exact (h.merge r d w (fun _ m _ t => ite_eq_right (w _ m _ t))
    (fun _ m _ t => ite_eq_right (w _ t _ m).symm)).parallel (parallel_child (G:=T) o v l)

end Journal

/-! Every detected leaf keeps both legs together. -/
theorem single (m : Binary root) (o : ∀ i, s i % 2 = 1)
    (g₀ : ∀ i ∈ L, a i = j) (tree : Tree A root h j L u) (q : Past h π p j L)
    (e : ∃ i ∈ L, i ≠ j) (b : ∀ i ∈ L, (h i).1 = 0) :
    Journal root a π p s L (leaf F p s j L) A u b₀ b₀ := by
  have l := q.leaf b
  cases tree with
  | node g _ _ w =>
    have t := w.exists_at j g
    rw [(q _ g).1.head.mp (b _ g)] at t
    omega
  | leaf g f _ z v =>
    obtain ⟨i,k,n⟩ := e
    have t := (f i).mp k
    have r : L = {j,i} := by
      ext y
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      constructor
      · intro w
        exact or_iff_not_imp_left.mpr (m y j i ((f y).mp w) t · n)
      · rintro (rfl|rfl)
        · exact g
        · exact k
    subst L
    exact ⟨.refl _,.pair j i,_,_,rfl,rfl,t.symm,
      fun _ _ v => (g₀ _ v.1).trans (g₀ _ v.2).symm,
      fun _ x _ y _ => ⟨x,y⟩,fun _ _ => .pair n l o,fun _ _ => Iff.rfl,Samples.flat v z⟩

theorem quiet (m : Binary root) (o : ∀ i, s i % 2 = 1)
    (g : ∀ j ∈ S, Shelf s p h j (part a j) (T j))
    (w : ∀ j ∈ S, Tree A root h j (part a j) u)
    (q : ∀ j ∈ S, Past h π p j (part a j))
    (e : ∀ i, a i ∈ S → (h i).2.1 = 0) :
    Journal root a π p s (a ⁻¹' S) (Join T S) (blocked a A) u b₀ b₀ := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => exact Journal.blank
  | @insert i S b _ ih =>
    have l := Set.mem_insert i S
    apply Journal.next o l ((g _ l).real o)
    · cases g _ l with
      | flat _ t d x =>
        rw [x]
        exact single m o (fun _ d => d) (w _ l) (q _ l) t d
      | high c _ _ _ _ a₁ =>
        exact False.elim ((a₁.exists_at _ c).ne' (e i (by rw [show a i = i from c];exact l)))
    · rw [Set.insert_sdiff_self_of_notMem b]
      have t {j} (h : j ∈ S) := Set.mem_insert_of_mem i h
      exact ih (fun _ h => g _ (t h)) (fun _ h => w _ (t h)) (fun _ h => q _ (t h))
        (fun _ h => e _ (t h))

/-! A positive recorded parent has all of its physical axes together. -/
set_option maxHeartbeats 900000 in
theorem assemble (o : ∀ i, s i % 2 = 1) (pos : 0 < t)
    (w : ∀ i ∈ L, p i = stretch d.price j t i) (l : j ∈ L)
    (c : Children A root j L d u v) (r : d.Inside s j L P)
    (e : Realizes (stretch d.price j t) s P (stars F j L))
    (m : Journal root d.pin π d.price s L (Join d.parts (centers d.pin L)) (blocked d.pin A) v b₀ b₁)
    (h : ∀ i ∈ L, a i = j)
    (store : ∀ (ω : Replace.Packet F), Prefix (push z b₁) ω → ∀ B : Op,
      (Branched.orderTag n ω).Known b₁.1 L π d.price s t j (vector j d L) B) :
    Journal root a π p s L P A u b₀ (push z b₁) := by
  obtain ⟨v₀,α,Q,B,y₀,rfl,k,f,_,k₀,q,x⟩ := m
  have b := (k₀ b₁ (.refl _)).taped.built
  have v : 0 < (t:ℤ) := by exact_mod_cast pos
  have y := wall_law r
  have g := approved r
  have u₀ := earlier_span o y g v b.good.sound (relation b rfl q r) e
  have e₀ := Prefix.append z b₁
  refine ⟨v₀.trans e₀,.stretchBy t α,_,_,?_,rfl,k,?_,fun _ g _ t _ => ⟨g,t⟩,?_,transferred b rfl q r,local_sample c r x l⟩
  · rw [Structure.nodes,← Nat.add_assoc,y₀]
    rfl
  · intro i j m
    exact (h i m.1).trans (h j m.2).symm
  · intro ω t₁
    have r₀ : Kept (Branched.orderTag n ω).Known false b₀.1 (.stretchBy t α) π
        (stretch d.price j t) s (installed Q d.price (wall d α.zone) j (vector j d α.zone))
        (B.trans (liftAt (wall d α.zone) j (vector j d α.zone) (pinned r l))) := by
      refine .raise (k₀ _ (e₀.trans t₁)) v l g y (fun _ g => wall_miss g) ?_
        (fun _ w => ite_eq_right w) (by simp)
        (fun _ l => installed_valid o y g b.good.sound u₀ l) ?_
      · intro i k t
        have z := Structure.member t
        rw [wall_at z.1 z.2,r.distinct _ z.1 _ z.2 (f _ _ t)]
      · rw [y₀]
        exact store _ t₁ _
    exact .adjust r₀ o (fun i v => ⟨rfl,(w i v).symm,rfl⟩)

/-! Run the same extraction recursion with the two-sided invariant on each completed subtree. -/
set_option maxHeartbeats 900000 in
theorem records (m : Binary root) (o : ∀ i, s i % 2 = 1)
    (f : Covers z a p h S)
    (g : ∀ j ∈ S, Shelf s p h j (part a j) (T j))
    (w : ∀ j ∈ S, Tree A root h j (part a j) u)
    (q : ∀ j ∈ S, Past h π p j (part a j)) (l : Roll.depth z < e) :
    Journal root a π p s (a ⁻¹' S) (Join T S) (blocked a A) u b₀ (walk e z b₀).1 ∧
      (walk e z b₀).2 + b₀.1*(2*n+8) = (walk e z b₀).1.1*(2*n+8)+n+3 := by
  induction e generalizing z a p h S T u b₀ with
  | zero => omega
  | succ e ih =>
    by_cases t : ∀ i, a i ∈ S → (h i).2.1 = 0
    · rw [done (f.quiet t)]
      exact ⟨quiet m o g w q t,by simp only [f.size];omega⟩
    obtain ⟨b,i,v,t₀,h₀⟩ := f.choose t
    have y := less i f.size ((f.head i v).trans h₀.symm)
      (by rw [(f.old i v).height];exact t₀)
    set j := a i
    have t₁ := (g j v).real o
    have t₂ := w j v
    have t₃ := q j v
    cases g j v with
    | flat _ _ b' _ =>
      exact False.elim (t₀.ne' ((t₃ i rfl).1.head.mp (b' _ rfl)))
    | @high _ _ _ _ _ d t x _ h₁ l₀ r₀ c a₀ j₀ _ z₀ =>
      have u : AtHead z a p h S j d t := ⟨f,v,x,h₀,l₀,r₀,c⟩
      obtain ⟨w',v'⟩ := t₂.opened c a₀
      rw [step b]
      have p₀ := u.inner a₀
      obtain ⟨f₁,m₁⟩ := ih (b₀:=b₀) p₀ j₀ v'.trees
        (fun _ w => t₃.previous c a₀ l₀ r₀ w) (by omega)
      rw [cells a₀] at f₁
      have r₁ := assemble (a:=a) (z:=z) o h₁ r₀ x v' a₀ (z₀ _ h₁) f₁
        (fun _ v => v) (fun _ h _ => u.entry h)
      obtain ⟨f₂,m₂⟩ := ih (b₀:=push z (walk e (kids z) b₀).1) u.rest
        (fun _ h => g _ h.1) (fun _ h => w _ h.1) (fun _ h => q _ h.1) (by omega)
      refine ⟨Journal.next o v t₁ r₁ f₂,?_⟩
      dsimp only
      rw [f.size]
      have t₄ (y : Replace.Packet F) : (push z y).1 * (2*n+8) = y.1*(2*n+8) + (2*n+8) :=
        Nat.succ_mul _ _
      rw [t₄] at m₂
      omega

/-! The emitted postorder structure induces precisely the physical owner partition on the active axes. -/
set_option maxHeartbeats 900000 in
theorem full (r : Binary root) (m : View A root h a B u) (v : Alt B)
    (intra : ∀ i j, a i = a j → B i j = 0) (t : ∀ i, TrueDepth (h i))
    (e : ∀ i, i ∈ L ↔ a i ∈ L) (d : ∀ i ∉ L, (h i).2.1 = 0)
    (o : ∀ i, s i % 2 = 1) (q : Roll.Shows z s p h a)
    (y : ∀ k ∈ centers a L, Shelf s p h k (part a k) (T k)) :
    ∃ α, Issued root (startPrices h a p) p s L A B α z ∧
      (∀ i j, α.together i j → a i = a j) ∧
      (∀ i ∈ L, ∀ j ∈ L, a i = a j → α.together i j) := by
  have f (k) (_ : k ∈ centers a L) : Past h (startPrices h a p) p k (part a k) := by
    intro i h'
    rw [startPrices,show a i = k from h']
    exact ⟨t _,rfl⟩
  have l : a ⁻¹' centers a L = L := Set.ext fun i =>
    ⟨fun g => (e _).mpr g.1,fun b => ⟨(e _).mp b,m.fixed i⟩⟩
  have c : Covers z a p h (centers a L) := by
    refine ⟨q.size,fun i _ => q.head i,fun i _ => q.price i,fun i _ => q.saved i,?_⟩
    intro i b
    rw [(q.saved _).height]
    exact d _ (fun h => b ⟨(e _).mp h,m.fixed i⟩)
  obtain ⟨j,y₀⟩ := records (b₀:=start z) r o c y (fun k h => m.trees k h.2) f
    (Nat.lt_succ_self _)
  rw [l] at j
  obtain ⟨_,α,P,A₀,len,rfl,b,h₀,h₁,k₀,_,s₀⟩ := j
  have g : (extract z).1 = α.nodes := by
    change 0 + α.nodes = (extract z).1 at len
    rwa [zero_add,eq_comm] at len
  have k := k₀ _ (.refl _)
  have h := k.taped.built
  have u₀ := whole m e d h.confined s₀
  have x₀ : physical (forestForm (matrixForm v) A₀) = A := by
    ext i j
    exact (u₀.project h.confined.one _ (Set.mem_univ i) (Set.mem_univ j)).trans
      (restore_entry m intra v _ _)
  refine ⟨α,?_,h₀,h₁⟩
  refine ⟨⟨rfl,b,fun i f => (original_base (t _) (d _ f) _ _ _).symm,P,A₀,v,h,x₀⟩,
    g,?_,P,A₀,v,k,fun _ _ f => intra _ _ (h₀ _ _ f),x₀⟩
  change (result z).2 + 0*(2*n+8) = (extract z).1*(2*n+8)+n+3 at y₀
  simpa [g] using y₀

end NR53.Phys.Reader.Collect.ByOwner
