import NR53.SpinRoot
import NR53.Flips

/-! P.17. Distinct toggle operators anticommute. Each real pair commutes with a disjoint list, and squaring the pair contributes exactly one minus sign. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
variable {i j : I} {X Y U : List I}

theorem exchange (a : i ≠ j) (x : D) :
    flip F i (flip F j x) = - flip F j (flip F i x) := by
  apply eq_neg_of_add_eq_zero_left
  have e := polar (axis F i,coord F i) (axis F j,coord F j) x
  simp only [coord,LinearMap.proj_apply,axis,Pi.single_eq_of_ne a,Pi.single_eq_of_ne a.symm,
    add_zero,zero_smul] at e
  exact e

theorem commute_flip (e : i ∉ X) (x : D) :
    toggle F X (flip F i x) = (-1:F)^X.length • flip F i (toggle F X x) := by
  induction X with
  | nil => simp [toggle]
  | cons j X h =>
    have m : j ≠ i := by rintro rfl; exact e (List.mem_cons_self ..)
    have r : i ∉ X := fun l => e (List.mem_cons_of_mem _ l)
    rw [toggle_cons,toggle_cons,h r,map_smul,exchange m,List.length_cons,pow_succ,
      mul_smul,neg_one_smul]

theorem commute_two (e : i ∉ X) (d : j ∉ X) (x : D) :
    toggle F X (flip F i (flip F j x)) = flip F i (flip F j (toggle F X x)) := by
  rw [commute_flip e,commute_flip d,map_smul,smul_smul,← mul_pow,neg_mul_neg,
    one_mul,one_pow,one_smul]

theorem square_two (a : i ≠ j) (x : D) :
    flip F i (flip F j (flip F i (flip F j x))) = -x := by
  rw [exchange a.symm (flip F j x),flip_twice,map_neg,flip_twice]

theorem commute_even (h : Even U.length) (d : U.Disjoint X) (x : D) :
    toggle F U (toggle F X x) = toggle F X (toggle F U x) := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    have r : i ∉ U := fun l => d l (List.mem_cons_self ..)
    rw [toggle_cons,commute_flip r,h.neg_one_pow,one_smul,ih
      (fun _ l w => d l (List.mem_cons_of_mem _ w)),toggle_cons]

/-! Read complete pairs in the order of a list of distinct identifiers. The number of repeated pairs is evaluated before taking its parity. -/
section
open scoped symmDiff
variable {J : Type} [DecidableEq J] {f : J × Bool → I} {l : List J}
  {S T : Finset J} {a : J}

section

def legs (f : J × Bool → I) (S : Finset J) : List J → List I
  | [] => []
  | a::l =>
    if a ∈ S then f (a,false)::f (a,true)::legs f S l else legs f S l

omit [DecidableEq I] in
theorem legs_mem {x : I} : x ∈ legs f S l ↔
    ∃ a ∈ l, a ∈ S ∧ ∃ b, x = f (a,b) := by
  induction l with
  | nil => simp [legs]
  | cons a l ih =>
    by_cases ha : a ∈ S <;> simp [legs,ha,ih,Bool.exists_bool]
    aesop

omit [DecidableEq I] in
theorem legs_out (h : Function.Injective f) (m : a ∉ l) (b : Bool) (S : Finset J) :
    f (a,b) ∉ legs f S l := by
  rw [legs_mem]
  rintro ⟨j,g,_,c,e⟩
  have v : a = j := congrArg Prod.fst (h e)
  exact m (v.symm ▸ g)

omit [DecidableEq I] [DecidableEq J] in
theorem pair_ne (h : Function.Injective f) (a : J) : f (a,false) ≠ f (a,true) :=
  fun e => Bool.false_ne_true (congrArg Prod.snd (h e))

omit [DecidableEq I] in
theorem legs_nodup (h : Function.Injective f) (v : l.Nodup) (S : Finset J) :
    (legs f S l).Nodup := by
  induction l with
  | nil => simp [legs]
  | cons a l ih =>
    rw [List.nodup_cons] at v
    by_cases g : a ∈ S <;> simp [legs,g,ih v.2,pair_ne h,legs_out h v.1]

def common (S T : Finset J) : List J → ℕ
  | [] => 0
  | a::l => if a ∈ S ∩ T then common S T l + 1 else common S T l

omit [DecidableEq I] in
theorem common_count (S T : Finset J) (v : l.Nodup) :
    common S T l = (l.toFinset ∩ (S ∩ T)).card := by
  induction l with
  | nil => simp [common]
  | cons a l ih =>
    rw [List.nodup_cons] at v
    have q : a ∉ l.toFinset ∩ (S ∩ T) := by simp [v.1]
    by_cases g : a ∈ S ∩ T
    · have w : insert a l.toFinset ∩ (S ∩ T) = insert a (l.toFinset ∩ (S ∩ T)) := by
        ext i
        by_cases b : i = a
        · subst i; exact iff_of_true (mem_inter.mpr ⟨mem_insert_self _ _,g⟩) (mem_insert_self _ _)
        · simp [b]
      rw [common,ite_eq_left g,ih v.2,List.toFinset_cons,w,card_insert_of_notMem q]
    · have w : insert a l.toFinset ∩ (S ∩ T) = l.toFinset ∩ (S ∩ T) := by
        ext i
        by_cases b : i=a
        · subst i; simp only [mem_inter,g,and_false]
        · simp [b]
      rw [common,ite_eq_right g,ih v.2,List.toFinset_cons,w]

end

/-! P.17.1 at the word level, with arbitrary overlap between the old and new sets of pairs. -/
theorem overlap (h : Function.Injective f) (m : l.Nodup) (S T : Finset J) (x : D) :
    toggle F (legs f S l) (toggle F (legs f T l) x) =
      (-1:F)^common S T l • toggle F (legs f (S ∆ T) l) x := by
  induction l with
  | nil => simp [legs,common,toggle]
  | cons a l ih =>
    rw [List.nodup_cons] at m
    have w := commute_two (F:=F) (legs_out h m.1 false S) (legs_out h m.1 true S)
    by_cases p : a ∈ S <;> by_cases q : a ∈ T
    · simp only [legs,common,mem_symmDiff,mem_inter,p,q,not_true_eq_false,and_false,
        true_and,or_self,↓reduceIte,toggle_cons]
      rw [w,square_two (pair_ne h a),ih m.2,pow_succ,mul_smul,neg_one_smul,smul_neg]
    · simp only [legs,common,mem_symmDiff,mem_inter,p,q,not_false_eq_true,and_false,
        true_and,true_or,↓reduceIte,toggle_cons,ih m.2,map_smul]
    · simp only [legs,common,mem_symmDiff,mem_inter,p,q,not_false_eq_true,false_and,
        and_true,false_or,↓reduceIte,toggle_cons]
      rw [w,ih m.2,map_smul,map_smul]
    · simpa [legs,common,p,q,mem_symmDiff] using ih m.2

theorem symmetry (h : Function.Injective f) (m : l.Nodup)
    (all : ∀ j, j ∈ l) (u : Even U.length) (d : U.Disjoint (legs f T l ++ Y))
    (q : (legs f T l ++ Y).Nodup)
    (w : (legs f (S ∆ T) l ++ Y ++ U).Nodup) :
    toggle F (legs f S l ++ U) (term F (legs f T l ++ Y)) =
      (-1:F)^(S ∩ T).card • term F (legs f (S ∆ T) l ++ Y ++ U) := by
  have z : l.toFinset ∩ (S ∩ T) = S ∩ T := by ext j; simp [all]
  rw [← from_empty q,← from_empty w,append,commute_even u d,append,overlap h m,
    common_count _ _ m,z,append,append]

/-! P.17.1. The oriented coefficient uses the displayed order. Reversing the list used to index a principal submatrix does not reorder the printed coefficient. -/
section
variable [Fintype I] {A G : Form F (I → F)}

omit [Fintype I] in
def pf (A : Form F (I → F)) (l : List I) : F := vac (A.C (term F l))

omit [Fintype I] in
theorem pf_test (h : X.Nodup) :
    pf A X ≠ 0 ↔ Regular (corner (physical A) X) := by
  have n : X.attach.Nodup := by simpa using h
  have f : ∀ i : Chosen X, i ∈ X.attach := fun i => by simp
  have e := A.paired (axis F ∘ (Subtype.val : Chosen X → I)) n f
  rw [← word_sub,show X.attach.map Subtype.val = X by simp] at e
  exact e

omit [Fintype I] in
theorem reverse_test (h : X.Nodup) :
    pf A X ≠ 0 ↔ Regular (corner (physical A) X.reverse) := by
  rw [← criterion (List.nodup_reverse.mpr h),rootFlip,LinearEquiv.trans_apply,pairing_apply,
    inverse,List.reverse_reverse,from_empty h]
  rfl

def Oriented (A G : Form F (I → F)) (X : List I) :=
  ∀ a, vac (A.C (toggle F X a)) = vac (G.C a) * pf A X

theorem oriented (h : X.Nodup) (r : Regular (corner (physical A) X)) :
    ∃ G, Principal X.reverse (physical A) (physical G) ∧ Oriented A G X := by
  obtain ⟨G,c,_,z,q⟩ := root (A:=A) (List.nodup_reverse.mpr h)
    ((reverse_test h).mp ((pf_test h).mpr r))
  simp only [inverse,List.reverse_reverse] at q
  have e : pf A X = c := by
    simpa [pf,from_empty h] using q 1
  exact ⟨G,z,fun a => by rw [q,e]⟩

omit [Fintype I] in
theorem Oriented.sign (g : Oriented A G (legs f S l ++ U))
    (h : Function.Injective f) (m : l.Nodup) (all : ∀ j, j ∈ l) (u : Even U.length)
    (d : U.Disjoint (legs f T l ++ Y)) (q : (legs f T l ++ Y).Nodup)
    (w : (legs f (S ∆ T) l ++ Y ++ U).Nodup) :
    pf A (legs f S l ++ U) * pf G (legs f T l ++ Y) =
      (-1:F)^(S ∩ T).card * pf A (legs f (S ∆ T) l ++ Y ++ U) := by
  have e := g (term F (legs f T l ++ Y))
  rw [symmetry h m all u d q w,map_smul,map_smul,smul_eq_mul] at e
  rw [mul_comm]
  exact e.symm

omit [Fintype I] in
theorem Oriented.regular (g : Oriented A G (legs f S l ++ U))
    (h : Function.Injective f) (m : l.Nodup) (all : ∀ j, j ∈ l) (u : Even U.length)
    (d : U.Disjoint (legs f T l ++ Y)) (q : (legs f T l ++ Y).Nodup)
    (w : (legs f (S ∆ T) l ++ Y ++ U).Nodup)
    (n : (legs f S l ++ U).Nodup) (r : Regular (corner (physical A) (legs f S l ++ U))) :
    Regular (corner (physical G) (legs f T l ++ Y)) ↔
      Regular (corner (physical A) (legs f (S ∆ T) l ++ Y ++ U)) := by
  have b : pf A (legs f S l ++ U) ≠ 0 := (pf_test n).mpr r
  rw [← pf_test q,← pf_test w]
  have e := congrArg (fun x : F => x ≠ 0) (g.sign h m all u d q w)
  simpa [mul_eq_zero,b] using e

end

/-! P.17.3. Exact preservation of the slack of every support containing the consumed singles, including supports that toggle a pair back. -/
section

def signedFee (w : J → ℤ) (S : Finset J) (a : J) := if a ∈ S then -w a else w a

omit [DecidableEq I] in
theorem symm_price (w : J → ℤ) (S T : Finset J) :
    ∑ i ∈ T, signedFee w S i = ∑ i ∈ S ∆ T, w i - ∑ i ∈ S, w i := by
  let R := S ∪ T
  have tab (A : Finset J) (f : J → ℤ) (h : A ⊆ R) :
      ∑ i ∈ A, f i = ∑ i ∈ R, if i ∈ A then f i else 0 := by
    rw [← sum_filter]
    have g : R.filter (· ∈ A) = A := by ext j; exact mem_filter.trans ⟨And.right,fun a => ⟨h a,a⟩⟩
    rw [g]
  have g : S ∆ T ⊆ R := by
    intro i h
    rw [mem_symmDiff] at h
    exact mem_union.mpr (h.imp And.left And.left)
  rw [tab T _ subset_union_right,tab _ w g,tab S w subset_union_left,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ S <;> by_cases k : i ∈ T <;> simp [signedFee,h,k,mem_symmDiff]

omit [DecidableEq I] in
theorem slack (w : J → ℤ) (p : I → ℤ) (T : Finset J) (Y : List I)
    (zero : ∑ j ∈ S, w j + weight p U = 0) :
    ∑ j ∈ T, signedFee w S j + weight p Y = ∑ j ∈ S ∆ T, w j + weight p (Y ++ U) := by
  rw [symm_price,show weight p (Y ++ U) = weight p Y + weight p U by simp [weight]]
  omega

theorem signed_legs (f : J × Bool → I) (S : Finset J) (h : Function.Injective f)
    (p : I → ℤ) (u : List I) (d : ∀ i, ∀ b, f (i,b) ∉ u) (all : ∀ j, j ∈ l) (a : J) :
    twist (legs f S l ++ u) p (f (a,false)) + twist (legs f S l ++ u) p (f (a,true)) =
      signedFee (fun j => p (f (j,false)) + p (f (j,true))) S a := by
  have e (b : Bool) : f (a,b) ∈ legs f S l ++ u ↔ a ∈ S := by
    simp only [List.mem_append,legs_mem,d,or_false]
    constructor
    · rintro ⟨j,_,y,k,w⟩
      have r : a=j := congrArg Prod.fst (h w)
      exact r.symm ▸ y
    · exact fun g => ⟨a,all _,g,b,rfl⟩
  by_cases w : a ∈ S <;> simp [twist,signedFee,e,w,add_comm]

end

/-! P.17. A single root exchanges the entire family of regular supports and preserves their exact slack. Singles being deleted are last in the chosen order. -/
section
variable [Fintype I] {A G : Form F (I → F)}

omit [DecidableEq I] [Fintype I] in
theorem clean_append (w : X.Nodup ∧ Y.Nodup ∧ X.Disjoint Y) : (X++Y).Nodup :=
  List.nodup_append.mpr ⟨w.1,w.2.1,fun _ ha _ hb e => w.2.2 ha (e.symm ▸ hb)⟩

def Singletons (f : J × Bool → I) (X : List I) :=
  X.Nodup ∧ ∀ a b, f (a,b) ∉ X

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem Singletons.away (u : Singletons f U) [DecidableEq J] (S : Finset J) (l : List J) :
    (legs f S l).Disjoint U := by
  intro i a b
  obtain ⟨j,_,_,k,rfl⟩ := legs_mem.mp a
  exact u.2 j k b

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem Singletons.join (v : Singletons f Y) (u : Singletons f U) (d : Y.Disjoint U) :
    Singletons f (Y++U) := by
  refine ⟨clean_append ⟨v.1,u.1,d⟩,?_⟩
  exact fun i b => by simp [v.2 i b,u.2 i b]

theorem supports (h : Function.Injective f) (m : l.Nodup) (all : ∀ j, j ∈ l)
    (u : Even U.length) (q : Singletons f U)
    (r : Regular (corner (physical A) (legs f S l ++ U)))
    (w : J → ℤ) (p : I → ℤ) (zero : ∑ j ∈ S, w j + weight p U = 0) :
    ∃ G : Form F (I → F), Principal (legs f S l ++ U).reverse (physical A) (physical G) ∧
      ∀ (T : Finset J) (Y : List I), Singletons f Y → Y.Disjoint U →
        (Regular (corner (physical G) (legs f T l ++ Y)) ↔
         Regular (corner (physical A) (legs f (S ∆ T) l ++ Y ++ U))) ∧
        pf A (legs f S l ++ U) * pf G (legs f T l ++ Y) =
          (-1:F)^(S ∩ T).card * pf A (legs f (S ∆ T) l ++ Y ++ U) ∧
        ∑ j ∈ T, signedFee w S j + weight p Y = ∑ j ∈ S ∆ T, w j + weight p (Y ++ U) := by
  have n : (legs f S l ++ U).Nodup :=
    clean_append ⟨legs_nodup h m S,q.1,q.away _ _⟩
  obtain ⟨G,k,v⟩ := oriented n r
  refine ⟨G,k,fun T Y b d => ?_⟩
  have a : (legs f T l ++ Y).Nodup :=
    clean_append ⟨legs_nodup h m T,b.1,b.away _ _⟩
  have e : (legs f (S ∆ T) l ++ Y ++ U).Nodup := by
    rw [List.append_assoc]
    exact clean_append ⟨legs_nodup h m _,(b.join q d).1,(b.join q d).away _ _⟩
  have z : U.Disjoint (legs f T l ++ Y) := by
    intro i g l
    exact (List.mem_append.mp l).elim (fun r => q.away T _ r g) (fun t => d t g)
  exact ⟨v.regular h m all u z a e n r,v.sign h m all u z a e,slack w p T Y zero⟩

end

end

end Spin

end NR53.Wedge
