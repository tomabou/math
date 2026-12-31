import NR53.PrintLocal
import NR53.PrintPick
import NR53.PrintField

/-! A simultaneous invariant of the plate family, support, leaf grouping, transfer map, and all physical matrix entries on the support. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys.Reader
open Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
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

def respects (root : Fin n → Fin n) : Spin.Structure (Fin n) → Prop
  | .void => True
  | .pair j i => root j = root i
  | .merge α β => respects root α ∧ respects root β
  | .stretchBy _ α => respects root α

theorem respects.charge (w : respects root α)
    (e : ∀ i ∈ α.zone, ∀ j ∈ α.zone, root i = root j → s i = s j) : α.uniform s := by
  induction α with
  | void => trivial
  | pair j i => exact e _ (by simp [Structure.zone]) _ (by simp [Structure.zone]) w
  | merge _ _ a b =>
    rw [respects] at w
    rw [Structure.uniform]
    exact ⟨a w.1 (fun _ i _ j => e _ (.inl i) _ (.inl j)),
      b w.2 (fun _ i _ j => e _ (.inr i) _ (.inr j))⟩
  | stretchBy _ _ a => exact a w e

theorem respects.closed (w : respects root α) {X : List (Fin n)}
    (e : ∀ i j, root i = root j → (i ∈ X ↔ j ∈ X)) : α.Closed X := by
  induction α with
  | void => trivial
  | pair j i => exact e _ _ w
  | merge _ _ a b =>
    rw [respects] at w
    rw [Structure.Closed]
    exact ⟨a w.1,b w.2⟩
  | stretchBy _ _ a => exact a w

def Printed (root : Fin n → Fin n) (π p s : Fin n → ℤ) (L : Set (Fin n))
    (P : FamilyOut F (Fin n)) (A : Matrix (Fin n) (Fin n) F) (u : Fin n → Fin n → F) :=
  ∃ (α : Spin.Structure (Fin n)) (Q : FamilyOut F (Fin n)) (A₀ : Op),
    α.zone = L ∧ respects root α ∧ Spin.Built false α π p s Q A₀ ∧ Parallel Q P ∧ Samples L A₀ u A

theorem Printed.change (m : Printed root π p s L P A u)
    (a : ∀ i ∈ L, ∀ j ∈ L, A i j = B i j) : Printed root π p s L P B u := by
  obtain ⟨_,_,_,l,g,b,t,x⟩ := m
  refine ⟨_,_,_,l,g,b,t,x.axis_at,?_⟩
  intro i h j k
  rw [← a i h j k,x.pair_at i h j k]

theorem Printed.pairs (m : Printed root π p s L P A u)
    (f : Printed root π p s G Q A u) (e : Disjoint L G)
    (a : ∀ i ∈ L, ∀ j ∈ G, A i j = 0) (b : ∀ i ∈ G, ∀ j ∈ L, A i j = 0) :
    Printed root π p s (L ∪ G) (Spin.combine P Q) A u := by
  obtain ⟨α,_,_,rfl,v,y,t,x⟩ := m
  obtain ⟨β,_,_,rfl,w,z,g,l⟩ := f
  exact ⟨.merge α β,_,_,rfl,And.intro v w,.merge y z e,t.combine g,
    x.join l y.confined z.confined e a b⟩

theorem Printed.parallel (m : Printed root π p s L P A u)
    (e : Parallel P Q) : Printed root π p s L Q A u := by
  obtain ⟨_,_,_,l,g,b,t,x⟩ := m
  exact ⟨_,_,_,l,g,b,fun w x => (t w x).trans (e w x),x⟩

/-! Join the actual children of a plate. Cross entries are held back until the parent's contraction. -/
section

def blocked (a : Fin n → Fin n) (A : Matrix (Fin n) (Fin n) F) :=
  Matrix.of fun i j => if a i = a j then A i j else 0

def part (a : Fin n → Fin n) (i : Fin n) := {j | a j = i}

variable {T : Fin n → FamilyOut F (Fin n)} {S : Set (Fin n)}

theorem Printed.blank :
    Printed root π p s ∅ (Join T ∅) A u := by
  refine ⟨.void,_,_,rfl,trivial,.void,?_,Samples.flat (by simp) (by simp)⟩
  intro w x
  constructor
  · rintro ⟨_,_,rfl,_,rfl,_⟩
    exact ⟨_,_,.empty _⟩
  · rintro ⟨_,_,g⟩
    cases g with
    | empty => exact ⟨0,1,rfl,rfl,rfl,rfl⟩
    | take m => exact False.elim m

theorem joined (o : ∀ i, s i % 2 = 1)
    (q : ∀ k ∈ S, Printed root π p s (part a k) (T k) A u)
    (e : ∀ k ∈ S, Realizes p s (T k) (stars F k (part a k))) :
    Printed root π p s (a ⁻¹' S) (Join T S) (blocked a A) u := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => exact Printed.blank
  | @insert i S b _ ih =>
    have h := ih (fun k m => q k (Set.mem_insert_of_mem _ m))
      (fun k m => e k (Set.mem_insert_of_mem _ m))
    have r : Printed root π p s (part a i) (T i) (blocked a A) u := by
      apply (q _ (Set.mem_insert _ _)).change
      intro j t k z
      exact (ite_eq_left (show a j = a k from Eq.trans t (Eq.symm z))).symm
    have c (j) (m : j ∈ part a i) (k) (v : k ∈ a ⁻¹' S) : a j ≠ a k := by
      intro l
      have f : a k = i := l.symm.trans m
      exact b (f ▸ (show a k ∈ S from v))
    have t : Disjoint (part a i) (a ⁻¹' S) :=
      Set.disjoint_left.mpr (fun _ f g => c _ f _ g rfl)
    have g := r.pairs h t (fun _ m _ v => ite_eq_right (c _ m _ v))
      (fun _ m _ v => ite_eq_right (c _ v _ m).symm)
    have z := parallel_child (G:=T) o (e i (Set.mem_insert _ _)) (Set.mem_insert i S)
    rw [show insert i S \ {i} = S from Set.insert_sdiff_self_of_notMem b] at z
    exact g.parallel z

end

/-! A single physical entry equals the child entry plus the pullback of the cross contact. This is the reconstruction rule at an arbitrary positive level. -/
theorem local_entry (l : Within L x) (r : Within L y) :
    (wall d L).val x y = x ⬝ᵥ d.K *ᵥ y := by
  rw [Contacts.coordinates]
  exact l.local_eq r (fun _ h _ g => wall_at h g)

theorem child_rows (c : Children A root j L d u v) (t : d.Inside s j L P)
    (m : i ∈ L) : Within L (v i) :=
  ((c.trees _ (t.child _ m)).local_row i rfl).widen (t.subset _ (t.child _ m))

theorem contact (c : Children A root j L d u v) (t : d.Inside s j L P)
    (m : i ∈ L) (w : k ∈ L) :
    A i k = (wall d L).val (v i) (v k) + blocked d.pin A i k := by
  rw [local_entry (child_rows c t m) (child_rows c t w),blocked,of_apply]
  split
  next l =>
    have a := (c.trees _ (t.child _ m)).local_row i rfl
    have b := (c.trees _ (t.child _ w)).local_row k rfl
    have e := a.local_eq (B:=0) b (fun i g k h =>
      t.distinct _ (t.subset _ (t.child _ m) g) _ (t.subset _ (t.child _ w) h)
        ((show d.pin i = _ from g).trans (l.trans (Eq.symm h))))
    rw [e,Matrix.zero_mulVec,dotProduct_zero,zero_add]
  next l => rw [add_zero,c.cross _ m _ w l]

theorem local_sample (c : Children A root j L d u v) (t : d.Inside s j L P)
    (m : Samples L A₀ v (blocked d.pin A)) (l : j ∈ L) :
    Samples L (A₀.trans (liftAt (wall d L) j (vector j d L) (pinned t l))) u A := by
  apply m.up _ (fun _ a _ b => contact c t a b)
  intro i w
  rw [c.entry i w]
  exact (child_rows c t w).same (fun _ e => (lift_eq e).symm)

/-! Reading a positive-length node. Validity at a single recorded length implies validity at every positive length of the restricted operator. -/
set_option maxHeartbeats 950000 in
theorem printed_high (o : ∀ i, s i % 2 = 1) (pos : 0 < t)
    (w : ∀ i ∈ L, p i = stretch d.price j t i)
    (l : j ∈ L) (c : Children A root j L d u v) (a : d.Inside s j L P)
    (e : Realizes (stretch d.price j t) s P (stars F j L))
    (m : Printed root π d.price s L (Join d.parts (centers d.pin L)) (blocked d.pin A) v) :
    Printed root π p s L P A u := by
  obtain ⟨α,Q,B,rfl,k,b,q,x⟩ := m
  have h : 0 < (t:ℤ) := by exact_mod_cast pos
  have y := wall_law a
  have g := approved a
  have v₀ := earlier_span o y g h b.good.sound (relation b rfl q a) e
  have r : Spin.Built false (.stretchBy t α) π (stretch d.price j t) s
      (installed Q d.price (wall d α.zone) j (vector j d α.zone))
      (B.trans (liftAt (wall d α.zone) j (vector j d α.zone) (pinned a l))) :=
    .raise b h l g y (fun _ g => wall_miss g)
      (fun _ v => ite_eq_right v) (by simp) (fun _ l => installed_valid o y g b.good.sound v₀ l)
  exact ⟨.stretchBy t α,_,_,rfl,k,.adjust r o (fun i v => ⟨rfl,(w i v).symm,rfl⟩),transferred b rfl q a,
    local_sample c a x l⟩

theorem cells (e : d.Inside s j L P) : d.pin ⁻¹' centers d.pin L = L :=
  Set.ext fun _ => ⟨fun g => e.subset _ g rfl,e.child _⟩

/-! Recognize an ordinary leaf by its physical two-element fibre and the zero stack height. The chosen end may be either endpoint. -/
def Binary (root : Fin n → Fin n) :=
  ∀ i j k, root i = root j → root k = root j → i ≠ j → k ≠ j → i = k

theorem printed_leaf (m : Binary root) (o : ∀ i, s i % 2 = 1)
    (a : Tree A root h j L u) (q : Past h π p j L)
    (e : ∃ i ∈ L, i ≠ j) (b : ∀ i ∈ L, (h i).1 = 0) :
    Printed root π p s L (leaf F p s j L) A u := by
  have l := q.leaf b
  cases a with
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
    exact ⟨.pair j i,_,_,rfl,t.symm,.pair n l o,fun _ _ => Iff.rfl,Samples.flat v z⟩

/-! Arbitrary saved branches yield the full mathematical input to the exchange theorem. The real log and the virtual certificate can use different proofs of the same stored plate. -/
theorem printed_shelf (m : Binary root) (o : ∀ i, s i % 2 = 1)
    (g : Shelf s p h j L P) (a : Tree A root h j L u) (q : Past h π p j L) :
    Printed root π p s L P A u := by
  induction g generalizing u with
  | flat _ e b l =>
    rw [l]
    exact printed_leaf m o a q e b
  | @high p h j L P d t v _ z e l w n y _ r ih =>
    obtain ⟨u',c⟩ := a.opened w n
    have b := joined (a:=d.pin) (S:=centers d.pin L) (T:=d.parts) o
      (fun k x => ih k x (c.trees _ x) (q.previous w n e l x))
      (fun k x => (y k x).real o)
    rw [cells n] at b
    exact printed_high o z l v c n (r _ z) b

end NR53.Phys.Reader
