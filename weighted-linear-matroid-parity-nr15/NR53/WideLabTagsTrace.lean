import NR53.WideLabUpperFace
import NR53.Badge

/-! D.3. The values on singleton and pair inputs uniquely fix a confined exterior operator. The identity includes axes outside the printed region. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Credentials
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
open Wedge.Recover
variable {D : Type} [DecidableEq D]
  {τ : Fin n → D → Prop} {q q' : Tagged F (Fin n) D}
  {J J' : Finset D} {v₀ : Inventory F D n} {e : D} {w z w' z' : ℤ}
  {S : Set (Fin n)} {T : Fin n → Tagged F (Fin n) D}
  {X Y Z : List (Fin n)} {B₀ B₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {g g' h₀ h₁ : Ext F (Fin n → F)}

theorem same (a : Spin A₀) (b : Spin B₀) (m : Confined A₀ L) (t : Confined B₀ L)
    (k : Samples L A₀ u A) (r : Samples L B₀ u A) : A₀ = B₀ := by
  have one (i : Fin n) : A₀ (basisElt F i) = B₀ (basisElt F i) := by
    by_cases e : i ∈ L
    · rw [k.axis_at i e,r.axis_at i e]
    rw [m.keep e,t.keep e]
  have linear : mat A₀ = mat B₀ := by
    have e (i : Fin n) : mat A₀ (axis F i) = mat B₀ (axis F i) := by
      change (vac (A₀ 1))⁻¹ • firstVec (A₀ (basisElt F i)) =
        (vac (B₀ 1))⁻¹ • firstVec (B₀ (basisElt F i))
      rw [m.one,t.one,one]
    apply LinearMap.ext
    intro y
    have f : ∑ i, y i • axis F i = y := Contacts.expand y
    rw [← f,map_sum,map_sum]
    simp only [map_smul,e]
  have quadratic : form A₀ = form B₀ := by
    apply form_ext
    intro i j
    by_cases f : i ∈ L
    · by_cases e : j ∈ L
      · rw [form_apply,form_apply,m.one,t.one]
        change vac (A₀ (basisElt F i * basisElt F j)) / _ = vac (B₀ (basisElt F i * basisElt F j)) / _
        rw [k.pair_at _ f _ e,r.pair_at _ f _ e]
      rw [Form.skew,Form.skew (form B₀),m.remote.no_contact e,t.remote.no_contact e]
    rw [m.remote.no_contact f,t.remote.no_contact f]
  apply LinearEquiv.ext
  intro x
  rw [factor a (vac_ne m.one),factor b (vac_ne t.one),m.one,t.one,linear,quadratic]

/-! One labelled choice and its ordered bottom pair word. Both inclusions in the support law hold on all axes. -/
def marked (τ : Fin n → D → Prop) (J : Finset D) := {i | ∃ e ∈ J, τ i e}

theorem marked_union (τ : Fin n → D → Prop) (J J' : Finset D) :
    marked τ (J ∪ J') = marked τ J ∪ marked τ J' := by
  ext k
  simp only [marked,Set.mem_ofPred_eq,mem_union,Set.mem_union]
  grind

def Identifies (τ : Fin n → D → Prop) (root : Fin n → Fin n) :=
  ∀ j e, τ j e → ∀ i, τ i e ↔ root i = root j

structure Word (τ : Fin n → D → Prop) (L : Set (Fin n)) (J : Finset D)
    (B₀ : Op) (g : Ext F (Fin n → F)) (X : List (Fin n)) : Prop where
  nodup : X.Nodup
  inside : ∀ i ∈ X, i ∈ L
  labels : ∀ i, i ∈ X ↔ i ∈ marked τ J
  central : ∀ z, z * term F X.reverse = term F X.reverse * z
  equation : g = B₀ (term F X.reverse)

def Read (τ : Fin n → D → Prop) (L : Set (Fin n))
    (A : Matrix (Fin n) (Fin n) F) (u : Fin n → Fin n → F)
    (J : Finset D) (g : Ext F (Fin n → F)) :=
  ∃ (B₀ : Op), Spin B₀ ∧ Confined B₀ L ∧ Samples L B₀ u A ∧ ∃ X, Word τ L J B₀ g X

theorem Read.apply (r : Read τ L A u J g) (a : Spin A₀) (b : Confined A₀ L)
    (m : Samples L A₀ u A) : ∃ X, Word τ L J A₀ g X := by
  obtain ⟨B₀,t,v,l,w⟩ := r
  rw [same a t b v m l]
  exact w

theorem Read.empty (r : Printed root π p s L P A u) : Read τ L A u ∅ 1 := by
  obtain ⟨α,Q,B₀,rfl,_,a,_,b⟩ := r
  exact ⟨_,a.operator,a.confined,b,[],List.nodup_nil,by simp,by simp [marked],
    fun _ => (mul_one _).trans (one_mul _).symm,a.confined.one.symm⟩

/-! Disjoint joins preserve both coordinates of the printed map and the union of the selected real labels. -/
theorem Read.change (v : Read τ L A u J g)
    (e : ∀ i ∈ L, ∀ j ∈ L, A i j = B i j) : Read τ L B u J g := by
  obtain ⟨A₀,b,q,m,h⟩ := v
  refine ⟨_,b,q,⟨m.axis_at,?_⟩,h⟩
  intro i r j t
  rw [← e i r j t,m.pair_at _ r _ t]

theorem Read.join (r : Read τ L A u J g) (k : Read τ G A u J' g')
    (d : Disjoint L G) (a : ∀ i ∈ L, ∀ j ∈ G, A i j = 0)
    (b : ∀ i ∈ G, ∀ j ∈ L, A i j = 0) :
    Read τ (L ∪ G) A u (J ∪ J') (g*g') := by
  obtain ⟨A₀,s,m,q,X,f⟩ := r
  obtain ⟨B₀,s',m',q',Y,h⟩ := k
  refine ⟨_,s.chain s',m.join m',q.join q' m m' d a b,X++Y,?_,?_,?_,?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨f.nodup,h.nodup,?_⟩
    intro i l j p e
    subst j
    exact Set.disjoint_left.mp d (f.inside i l) (h.inside i p)
  · intro i l
    exact (List.mem_append.mp l).imp (f.inside i) (h.inside i)
  · intro i
    rw [List.mem_append,f.labels,h.labels,marked_union,Set.mem_union]
  · intro z
    rw [List.reverse_append,show term F (Y.reverse++X.reverse) = _ from word_append _ _ _,
      ← mul_assoc,h.central,mul_assoc,f.central,mul_assoc]
  have a₀ : OnAxes L (term F X.reverse) :=
    term_in (fun i l => f.inside i (List.mem_reverse.mp l))
  have v : OnAxes Lᶜ (term F Y.reverse) :=
    term_in (fun i l => Set.disjoint_left.mp d.symm (h.inside i (List.mem_reverse.mp l)))
  have w := (m.inside (Set.Subset.refl _) a₀).more
    (show L ⊆ Gᶜ from fun _ t => Set.disjoint_left.mp d t)
  rw [LinearEquiv.trans_apply,List.reverse_append,
    show term F (Y.reverse++X.reverse) = _ from word_append _ _ _,
    m.remote.product v,← h.central,m'.remote.product w,f.equation,h.equation]

/-! The exact order chosen in a recovery answer can be used directly. Missing children contribute the empty word. -/
def Certified (τ : Fin n → D → Prop) (L : Set (Fin n))
    (A : Matrix (Fin n) (Fin n) F) (u : Fin n → Fin n → F)
    (q : Tagged F (Fin n) D) :=
  ∀ ⦃J w z g g'⦄, q J w z g g' → Read τ L A u J g

theorem certified_children (o : ∀ i, s i % 2 = 1)
    (r : ∀ k ∈ S, Certified τ (part a k) A u (T k))
    (b : ∀ k ∈ S, Printed root π p s (part a k) (forget (T k)) A u)
    (e : ∀ k ∈ S, Realizes p s (forget (T k)) (stars F k (part a k))) :
    Certified τ (a ⁻¹' S) (blocked a A) u (Use T S) := by
  intro J w v g g' c
  induction c with
  | empty => exact .empty (joined (T:=fun i => forget (T i)) o b e)
  | @take S k w v w' v' g g' h h' J J' y t _ ih =>
    have d : Read τ (part a k) (blocked a A) u J g := by
      apply (r k y t).change
      intro i m j n
      exact (ite_eq_left (show a i = a j from Eq.trans m (Eq.symm n))).symm
    have f := ih (fun i z => r _ z.1) (fun i z => b _ z.1) (fun i z => e _ z.1)
    have h (i) (m : i ∈ part a k) (j) (n : j ∈ a ⁻¹' (S \ {k})) : a i ≠ a j :=
      fun v => n.2 (v.symm.trans m)
    have z : Disjoint (part a k) (a ⁻¹' (S \ {k})) :=
      Set.disjoint_left.mpr (fun _ g f => h _ g _ f rfl)
    have t₀ := d.join f z (fun _ m _ n => ite_eq_right (h _ m _ n))
      (fun _ m _ n => ite_eq_right (h _ n _ m).symm)
    rw [show a ⁻¹' S = part a k ∪ a ⁻¹' (S \ {k}) by ext; simp only [part, Set.mem_preimage,
      Set.mem_union,Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_ofPred_eq];grind]
    exact t₀

/-! Recover the exact same word through the public Plate interface and through its confined lift. -/
theorem Read.high (c : Children A root j L d u v) (t : d.Inside s j L P)
    (r : Read τ L (blocked d.pin A) v J g) (l : j ∈ L) :
    Read τ L A u J (d.expose j g) := by
  obtain ⟨B₀,a,m,b,X,q⟩ := r
  have d₀ := isolated (h:=pinned t l) l (fun i h => wall_miss (d:=d) h)
    (fun i e => show vector j d L i = 0 from ite_eq_right e)
  have on : OnAxes L g := by
    rw [q.equation]
    exact m.inside (Set.Subset.refl _) (term_in (fun _ y => q.inside _ (List.mem_reverse.mp y)))
  refine ⟨_,a.chain (lift_spin _ _ _ _),m.thenOp d₀,local_sample c t b l,
    X,q.nodup,q.inside,q.labels,q.central,?_⟩
  rw [← expose on,LinearEquiv.trans_apply,← q.equation]
  rfl

theorem certified_high (c : Children A root j L d u v) (t : d.Inside s j L (forget q))
    (l : j ∈ L) (r : Certified τ L (blocked d.pin A) v (Use T (centers d.pin L)))
    (back : Takes (Use T (centers d.pin L)) q (d.expose j)) : Certified τ L A u q := by
  intro J w z g g' a
  obtain ⟨_,⟨_,_,h⟩,rfl⟩ := back a
  exact (r h).high c t l

/-! For a genuine two-axis leaf, the named ordinary pair has precisely the two displayed endpoints. -/
theorem certified_leaf (r : Identifies τ root) (m : Binary root) (k : τ j e)
    (a : Tree A root h j L u) (t : Past h π p j L)
    (b : ∀ i ∈ L, (h i).1 = 0) :
    Certified τ L A u (ordinary F p s j L e) := by
  cases a with
  | node g _ _ w =>
    have z := w.exists_at j g
    rw [(t _ g).1.head.mp (b _ g)] at z
    omega
  | leaf g f _ z v =>
    intro J w d x y c
    have u₀ : Spin (LinearEquiv.refl F (Ext F (Fin n → F))) := fun q => ⟨q,fun _ => rfl⟩
    have a₀ : Confined (LinearEquiv.refl F (Ext F (Fin n → F))) L :=
      ⟨fun _ _ _ h => h,fun _ _ _ => rfl,by intros; rfl,rfl⟩
    refine ⟨_,u₀,a₀,Samples.flat v z,?_⟩
    rcases c with ⟨rfl,_,_,rfl,_⟩|⟨rfl,i,l,n,_,_,rfl,_⟩
    · exact ⟨[],List.nodup_nil,by simp,by simp [marked],
        fun _ => (mul_one _).trans (one_mul _).symm,rfl⟩
    refine ⟨[j,i],by simp [Ne.symm n],by simp [l,g],?_,Pick.full.central,?_⟩
    · intro b
      simp only [marked,Set.mem_ofPred_eq,mem_singleton,exists_eq_left,r _ _ k b,
        List.mem_cons,List.not_mem_nil,or_false]
      exact ⟨fun x => Or.elim x (congrArg root)
        (fun h => (congrArg root h).trans ((f i).mp l)),
        fun y => or_iff_not_imp_left.mpr (fun q => m b j i y ((f i).mp l) q n)⟩
    change _ = basisElt F i * (basisElt F j * 1)
    rw [mul_one]

/-! D.3. Every registered labelled offer identifies exactly the physical axes of its input. Equality of samples permits an independently rebuilt postorder. -/
theorem certified (r : Identifies τ root) (m : Binary root) (o : ∀ i, s i % 2 = 1)
    (b : Badge τ v₀ s p h j L q) (f : Tree A root h j L u) (t : Past h π p j L) :
    Certified τ L A u q := by
  induction b generalizing u with
  | leaf _ _ g _ v e =>
    rw [e]
    exact certified_leaf r m v f t g
  | @high p h j L q d a T v _ z e l w y low _ _ _ _ back _ ih =>
    obtain ⟨u',c⟩ := f.opened w y
    apply certified_high c y v _ back
    have b := certified_children (a:=d.pin) (S:=centers d.pin L) (T:=T) o
      (fun k x => ih k x (c.trees _ x) (t.previous w y e l x))
      (fun k x => printed_shelf m o (low k x).shelf (c.trees _ x) (t.previous w y e l x))
      (fun k x => (low k x).shelf.real o)
    rwa [cells y] at b

end NR53.Phys.Reader.Credentials
