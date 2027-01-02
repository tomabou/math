import NR53.PortAlgebra
import NR53.PortFamily

/-! Two isolated dummy ends leave the ordered word of their mates. An additional dummy makes the remaining scalar zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Module Skew Skew.Hubs Wedge
variable {F U H : Type} [Field F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {i j : Fin n}
  {f : Fin n → Prop} {m : Fin n → Fin n} {p s : Fin n → ℤ} {Z : Finset (Fin n)}
  {S T : Set H} {w u : ℤ} {x y : Ext F (Fin n → F)}

def residualTest (A : Form F (Fin n → F)) (i j : Fin n) (x : Ext F (Fin n → F)) :=
  vac (A.C (basisElt F i * (basisElt F j * x)))

theorem second_gate (a : AllGates D f) (g : f j) (h : ¬ f (m j)) (z : Fin n)
    (x : Ext F (Fin n → F)) :
    -vac ((matrixForm D.form).C (basisElt F z * axisCut D.c (leafPair F m j * x))) =
      residualTest (matrixForm D.form) z (m j) x := by
  rw [leafPair,mul_assoc,axisCut_one,axisCut_one,a.onGate j g,a.offGate _ h,
    zero_smul,one_smul,zero_sub,mul_neg,map_neg,map_neg,neg_neg,mul_sub,mul_sub,
    map_sub,map_sub,vanish_left a g,sub_zero]
  rfl

theorem third_gate (a : AllGates D f) (g : f j) (b c : Fin n) (x : Ext F (Fin n → F)) :
    residualTest (matrixForm D.form) b c (leafPair F m j * x) = 0 := by
  have q : basisElt F (m j) * basisElt F j = -(basisElt F j * basisElt F (m j)) :=
    gen_swap _ _
  rw [residualTest,leafPair,q,neg_mul,mul_assoc (basisElt F j),mul_neg,mul_neg,
    map_neg,map_neg,vanish_left a g,neg_zero]

theorem zero_test (A : Form F (Fin n → F)) (c : Fin n → F)
    (h : axisCut (axis F i) x = 0) : tested A c (axis F i) x = 0 := by
  rw [via_gate,h,map_zero,map_zero,map_zero,neg_zero]

/-! The order of the two singleton axes changes only the sign, also when the field has characteristic two. -/
theorem two_list {I : Type} [DecidableEq I] {i j : I} (h : i ≠ j) :
    ({i,j} : Finset I).toList = [i,j] ∨ ({i,j} : Finset I).toList = [j,i] := by
  let l := ({i,j} : Finset I).toList
  have p : l.length = 2 := by simp [l,h]
  have e : i ∈ l := by simp [l]
  have d : j ∈ l := by simp [l]
  change l = [i,j] ∨ l = [j,i]
  clear_value l
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp p
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e d
  grind

theorem swap_test (h : i ≠ j) (A : Form F (Fin n → F)) :
    vac (A.C (fixedAxes F {i,j} * x)) ≠ 0 ↔ residualTest A i j x ≠ 0 := by
  rcases two_list h with t|t
  · rw [fixedAxes,t,word,word,word,mul_one,mul_assoc]; rfl
  · rw [fixedAxes,t,word,word,word,mul_one,gen_swap,neg_mul,map_neg,map_neg,
        neg_ne_zero,mul_assoc]; rfl

theorem payable_pair (h : i ≠ j) (A : Form F (Fin n → F)) :
    payable P S A {i,j} w ↔
      ∃ x, Wedge.Raw (Join P S) w x ∧ residualTest A i j x ≠ 0 := by
  unfold payable
  simp only [swap_test h]

/-! Move a participating part to the front of a raw product. The second grade and the tight term are existential and remain unobservable. -/
section
variable {A : Set H} {k : H} {a : ℤ} {b : Ext F (Fin n → F)}

theorem pick_part (g : Central P) (e : Join P S w a x b) (A : Set H) :
    Wedge.Raw (Join P (S \ A)) w x ∨
    ∃ k ∈ S ∩ A, ∃ u y, Wedge.Raw (P k) u y ∧ ¬(u = 0 ∧ y = 1) ∧ ∃ v z, Wedge.Raw (Join P (S \ {k})) v z ∧
      w = u+v ∧ x = y*z := by
  induction e with
  | empty => exact Or.inl ⟨_,_,.empty _⟩
  | @take S k u a v d y b z t r q j ih =>
    by_cases null : u = 0 ∧ y = 1
    · obtain ⟨rfl,rfl⟩ := null
      rw [zero_add,one_mul]
      rcases ih with o|⟨i,⟨h,m⟩,l,d,p,e,v,x,⟨a₀,b₀,t'⟩,rfl,rfl⟩
      · obtain ⟨_,_,u⟩ := o
        exact Or.inl ⟨_,_,u.weaken (by grind)⟩
      exact Or.inr ⟨i,⟨h.1,m⟩,l,d,p,e,v,x,⟨_,_,t'.weaken (by grind)⟩,rfl,rfl⟩
    by_cases c : k ∈ A
    · exact Or.inr ⟨k,⟨r,c⟩,u,y,⟨a,b,q⟩,null,v,z,⟨d,t,j⟩,rfl,rfl⟩
    rcases ih with ⟨l,f,o⟩|⟨i,⟨h,m⟩,w,x,p,ne,w',x',⟨b',y',t'⟩,rfl,rfl⟩
    · exact Or.inl ⟨_,_,.take ⟨r,c⟩ q (o.weaken (by grind))⟩
    obtain ⟨d',b₀,q'⟩ := p
    refine Or.inr ⟨i,⟨h.1,m⟩,w,x,⟨_,_,q'⟩,ne,_,_,
      ⟨_,_,.take (show k ∈ S \ {i} from ⟨r,fun e => c ((show k = i from e).symm ▸ m)⟩)
        q (t'.weaken (by grind))⟩,by omega,?_⟩
    rw [← mul_assoc,g q' y,mul_assoc]

theorem put_part (a : k ∈ S) (b : Wedge.Raw (P k) u x)
    (c : Wedge.Raw (Join P (S \ {k})) w y) :
    Wedge.Raw (Join P S) (u+w) (x*y) := by
  obtain ⟨_,_,e⟩ := b
  obtain ⟨_,_,h⟩ := c
  exact ⟨_,_,.take a e h⟩

theorem trim_raw (a : Wedge.Raw (Join P S) w x) (h : S ⊆ T) : Wedge.Raw (Join P T) w x := by
  obtain ⟨u,y,g⟩ := a
  exact ⟨u,y,g.weaken h⟩

end

/-! Expose a designated gate, and then any further charged gate. Parts with empty choice are ignored. -/
namespace Auxiliary
variable (a : Auxiliary R P f m p s)

section

include a

theorem selected (e : Wedge.Raw (Join P S) w x) (h : f i)
    (v : tested (matrixForm D.form) D.c (axis F i) x ≠ 0) :
    ∃ u y, Wedge.Raw (Join P (S \ {R.ofAxis i})) u y ∧
      w = duty p m i + u ∧ x = leafPair F m i * y := by
  obtain ⟨_,_,q⟩ := e
  rcases pick_part (a.shape.central a.odd) q {R.ofAxis i} with
    cut | ⟨k,⟨_,r⟩,u,z,b,l,t,y,g,rfl,rfl⟩
  · exact (v (zero_test _ _ (a.absent cut (by simp)))).elim
  have c : k = R.ofAxis i := r
  subst k
  obtain ⟨rfl,rfl⟩ := a.price h b l
  exact ⟨_,_,g,rfl,rfl⟩

theorem another (e : Wedge.Raw (Join P S) w x) :
    Wedge.Raw (Join P (others R f)) w x ∨
    ∃ j, f j ∧ R.ofAxis j ∈ S ∧ ∃ u y, Wedge.Raw (Join P (S \ {R.ofAxis j})) u y ∧
      w = duty p m j + u ∧ x = leafPair F m j * y := by
  obtain ⟨_,_,q⟩ := e
  rcases pick_part (a.shape.central a.odd) q {k | f (R.hub k)} with
    cut | ⟨k,⟨s,h⟩,v,z,b,l,t,y,g,rfl,rfl⟩
  · exact Or.inl (trim_raw cut (fun _ m => m.2))
  refine Or.inr ⟨R.hub k,h,by rwa [R.own],t,y,?_,?_,?_⟩
  · rwa [R.own]
  · exact congrArg (·+t) (a.price h (by rw [R.own];exact b) l).1
  · exact congrArg (·*y) (a.price h (by rw [R.own];exact b) l).2

theorem distinct (h : f i) (g : f j) :
    R.ofAxis i ≠ R.ofAxis j ↔ i ≠ j := by
  apply not_congr
  refine ⟨fun e => ?_,congrArg _⟩
  exact (a.head i h).symm.trans ((congrArg R.hub e).trans (a.head j g))

end

/-! Exact two-gate formula with arbitrary old parts. The proof uses scalar contractions and requires no choice of a pivot inside any surviving branch. -/
section

include a

theorem separate_mates (h : f i) (k : f j) (e : i ≠ j) : m i ≠ m j := by
  intro d
  exact (a.distinct h k).mpr e ((a.single _ h).mate.1.symm.trans
    ((congrArg R.ofAxis d).trans (a.single _ k).mate.1))

theorem face (h : f i) (k : f j)
    (z : Wedge.Raw (Join P (Set.univ \ {R.ofAxis i})) w (leafPair F m j * x)) :
    tested (matrixForm D.form) D.c (axis F i) (leafPair F m i * (leafPair F m j * x)) =
      residualTest (matrixForm D.form) (m i) (m j) x := by
  rw [peel_gate (a.separate h) (a.absent z (by simp)) D.c (a.gates.offGate _ (a.free h))]
  exact second_gate a.gates k (a.free k) _ _

theorem tariff (h : f i) :
    fees R P (axis F i) w ↔
    ∃ j, f j ∧ i ≠ j ∧ ∃ v, payable P (others R f) (matrixForm D.form) {m i,m j} v ∧
      w = duty p m i + (duty p m j + v) := by
  constructor
  · rintro ⟨b,x,y,g,t⟩
    obtain ⟨u,z,q,rfl,rfl⟩ := a.selected ⟨b,y,g⟩ h t
    rcases a.another q with r|⟨j,k,l,v,d,c,rfl,rfl⟩
    · rw [peel_gate (a.separate h) (a.absent q (by simp)) D.c (a.gates.offGate _ (a.free h)),
        a.no_source r,mul_zero,map_zero,map_zero,neg_zero] at t
      exact (t rfl).elim
    have e : i ≠ j := ((a.distinct k h).mp l.2).symm
    rw [a.face h k q] at t
    rcases a.another c with d'|⟨o,h₀,_,_,_,_,_,rfl⟩
    · refine ⟨j,k,e,v,?_,rfl⟩
      exact (payable_pair (a.separate_mates h k e) _).mpr ⟨d,d',t⟩
    · exact (t (third_gate a.gates h₀ _ _ _)).elim
  · rintro ⟨j,k,e,v,g,rfl⟩
    obtain ⟨z,u,d⟩ := (payable_pair (a.separate_mates h k e) _).mp g
    have t : Wedge.Raw (Join P (Set.univ \ {R.ofAxis i})) (duty p m j+v) (leafPair F m j*z) := by
      apply put_part (S:=Set.univ \ {R.ofAxis i}) (k:=R.ofAxis j) ⟨Set.mem_univ _,(a.distinct k h).mpr e.symm⟩ (a.charged k)
      apply trim_raw u
      intro l r
      exact ⟨⟨Set.mem_univ _,fun eq => r (by rw [show l = R.ofAxis i from eq,a.head _ h];exact h)⟩,
        fun eq => r (by rw [show l = R.ofAxis j from eq,a.head _ k];exact k)⟩
    obtain ⟨w,y,b⟩ := put_part (Set.mem_univ _) (a.charged h) t
    exact ⟨w,_,y,b,by rwa [a.face h k t]⟩

end

end Auxiliary

end NR53.Front
