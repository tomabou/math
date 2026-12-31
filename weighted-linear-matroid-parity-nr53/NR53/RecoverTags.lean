import NR53.RecoverPrescribed
import NR53.PoolExact

/-! The family is indexed by the original pair IDs in the returned support. A nonzero scalar of a child does not discard those IDs. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge.Recover
open Matrix Finset Module Skew
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {P : FamilyOut F I} {p s : I → ℤ} {j : I} {L : Set I}
  {d : F} {z v : I → F} {w b : ℤ} {x : Ext F (I → F)}

section

abbrev Tagged (F I D : Type) [Field F] := Finset D → FamilyOut F I

variable {D : Type} [DecidableEq D] {A : Tagged F I D}
    {Q : H → Tagged F I D} {S : Set H} {J : Finset D} {y : Ext F (I → F)}

def forget (A : Tagged F I D) : FamilyOut F I :=
  fun w b x y => ∃ J, A J w b x y

inductive Use (Q : H → Tagged F I D) : Set H → Tagged F I D
  | empty (S : Set H) : Use Q S ∅ 0 0 1 1
  | take {S : Set H} {k : H} {w b u d : ℤ} {x y z t : Ext F (I → F)}
      {J K : Finset D} :
      k ∈ S → Q k J w b x y → Use Q (S \ {k}) K u d z t →
      Use Q S (J ∪ K) (w+u) (b+d) (x*z) (y*t)

omit [Fintype I] [DecidableEq I] in
theorem Use.join (h : Use Q S J w b x y) :
    Join (fun i => forget (Q i)) S w b x y := by
  induction h with
  | empty => exact .empty _
  | take a v _ ih => exact .take a ⟨_,v⟩ ih

omit [Fintype I] [DecidableEq I] in
theorem rejoin (h : Join (fun i => forget (Q i)) S w b x y) :
    ∃ J, Use Q S J w b x y := by
  induction h with
  | empty => exact ⟨_,.empty _⟩
  | take a v _ ih =>
    obtain ⟨J,v⟩ := v
    obtain ⟨K,p⟩ := ih
    exact ⟨_,.take a v p⟩

omit [Fintype I] [DecidableEq I] in
theorem forget_use (Q : H → Tagged F I D) (S : Set H) :
    forget (Use Q S) = Join (fun i => forget (Q i)) S := by
  funext w b x y
  exact propext ⟨fun ⟨_,v⟩ => v.join,rejoin⟩

def move (A : Tagged F I D) (L N : Ext F (I → F) →ₗ[F] Ext F (I → F)) :
    Tagged F I D := fun J => transfer (A J) L N

omit [Fintype I] [DecidableEq I] [DecidableEq D] in
theorem forget_move (A : Tagged F I D) (L N : Ext F (I → F) →ₗ[F] Ext F (I → F)) :
    forget (move A L N) = transfer (forget A) L N := by
  funext w b x y
  apply propext
  constructor
  · rintro ⟨J,a,e,v,u,r⟩
    exact ⟨a,e,⟨J,v⟩,u,r⟩
  rintro ⟨a,e,⟨J,v⟩,u,r⟩
  exact ⟨J,a,e,v,u,r⟩

end

/-! The product witness uses the union of all returned pair masks. This includes children whose returned scalar is nonzero. -/
section
variable {D : Type} [DecidableEq D] {A : Tagged F I D}
    {Q : H → Tagged F I D} {S : Set H} {J : Finset D} {y : Ext F (I → F)}
open Cofactor
variable {V : Type} [DecidableEq V] {a : V → H} {labels : V → Finset D}
    {g : V → F} {m : V × Bool → I → F} {l : List V}

section

def Chosen (Q : H → Tagged F I D) (a : V → H) (labels : V → Finset D)
    (g : V → F) (m : V × Bool → I → F) :=
  ∀ i, ∃ w b x, ∃ c : F, c ≠ 0 ∧ Q (a i) (labels i) w b x (c • pair g m i)

omit [Fintype I] [DecidableEq I] in
theorem Chosen.join (r : Chosen Q a labels g m) (v : Function.Injective a)
    (u : l.Nodup) (h : ∀ i ∈ l, a i ∈ S) :
    ∃ w b x, ∃ c : F, c ≠ 0 ∧
      Use Q S (l.toFinset.biUnion labels) w b x (c • product g m l) := by
  induction l generalizing S with
  | nil =>
    exact ⟨0,0,1,1,one_ne_zero,by rw [one_smul,List.toFinset_nil,show (∅ : Finset V).biUnion labels = ∅ by ext; simp]; exact .empty _⟩
  | cons i l ih =>
    obtain ⟨z,n⟩ := List.nodup_cons.mp u
    obtain ⟨w,b,x,c,ne,q⟩ := r i
    have t : ∀ j ∈ l, a j ∈ S \ {a i} := by
      intro j p
      exact ⟨h _ (List.mem_cons_of_mem _ p),fun e => z (v e ▸ p)⟩
    obtain ⟨k,d,y,e,j,p⟩ := ih n t
    refine ⟨w+k,b+d,x*y,c*e,mul_ne_zero ne j,?_⟩
    have w := Use.take (h i List.mem_cons_self) q p
    rw [smul_mul_assoc,mul_smul_comm,smul_smul] at w
    rw [List.toFinset_cons,show (insert i l.toFinset).biUnion labels = labels i ∪ l.toFinset.biUnion labels by ext; simp [Finset.mem_biUnion]]
    exact w

variable [Fintype V]

omit [Fintype I] [DecidableEq I] in
theorem Chosen.all (r : Chosen Q a labels g m) (v : Function.Injective a) (h : ∀ i, a i ∈ S) :
    ∃ w b x, ∃ c : F, c ≠ 0 ∧ Use Q S (univ.biUnion labels) w b x
      (c • product g m univ.toList) := by
  simpa only [toList_toFinset] using r.join v univ.nodup_toList (fun i _ => h i)

omit [Fintype I] in
theorem Chosen.root (r : Chosen Q a labels g m) (v : Function.Injective a)
    (h : ∀ i, a i ∈ S) {A : Form F (I → F)} {Z : Finset I}
    (t : Regular ((cross A).table (seats Z g m))) :
    ∃ w b x y, Use Q S (univ.biUnion labels) w b x y ∧ vac (A.C (fixedAxes F Z * y)) ≠ 0 := by
  obtain ⟨w,b,x,c,k,p⟩ := r.all v h
  refine ⟨w,b,x,_,p,?_⟩
  rw [mul_smul_comm,map_smul,map_smul,smul_eq_mul]
  exact mul_ne_zero k ((prescribed univ.nodup_toList (by simp)).mpr t)

end

/-! A named child support is carried through the parent map. Forgetting names gives exactly the original family of the dictionary. -/
section
variable [Fintype V]
  {G : Family F I U} {R : Hubs G H} [Fintype U]
  {E : R.Resolution} {k : H} {f : I → F} {B : Form F (I → F)}

def mount (E : R.Resolution) (k : H) (j : I) (f : I → F) (B : Form F (I → F))
    (Q : H → Tagged F I D) :=
  move (Use Q {h | E.together k h}) ((push (rebase j f)).toLinearMap.comp B.C)
    (branch R j (E.row k))

theorem forget_mount (E : R.Resolution) (k : H) (j : I) (f : I → F) (B : Form F (I → F))
    (Q : H → Tagged F I D) :
    forget (mount E k j f B Q) = parent E k j f B (fun i => forget (Q i)) := by
  rw [mount,forget_move,forget_use]
  rfl

theorem Chosen.report (r : Chosen Q a labels g m) (u : Function.Injective a)
    (h : ∀ i, E.together k (a i)) (e : z j = 0)
    (t : Test (merged (matrixForm G.form) g m) (project m (E.row k)) (project m z) 0) :
    let y := up (matrixForm G.form) g m (E.row k) z
    Shot (mount E k j f B Q (univ.biUnion labels)) j z (y none) (clear j (y ∘ some)) := by
  let l := (univ (α:=V)).toList
  obtain ⟨w,b,x,c,n,p⟩ := r.all (S:={b | E.together k b}) u h
  obtain ⟨v,y,q⟩ := Cofactor.physical (matrixForm G.form) g m (l:=l) univ.nodup_toList
    (by simp [l]) (E.row k) z t
  dsimp only
  refine ⟨?_,clear_self _,?_⟩
  · refine ⟨w,b,_,_,mul_ne_zero n v,_,_,p,rfl,?_⟩
    conv_lhs => rw [map_smul,Recover.read,y,scaled,smul_smul]
    rfl
  · rw [clear_dot e]
    rw [dotProduct,Fintype.sum_option] at q
    simpa [Skew.cons,dotProduct,Function.comp_def] using q

omit [DecidableEq D] in
theorem Shot.named (h : Shot (A J) j z d v) (g : Realizes p s (forget A) (stars F j L))
    (u : Query p s j L w b z) : Graded (A J) p s j L w b d v := by
  obtain ⟨t,l,x,c,e,a⟩ := h.has
  have m : forget A t l x (c • blade j d v) := ⟨J,a⟩
  have o : Shot (forget A) j z d v := ⟨⟨t,l,x,c,e,m⟩,h.clear,h.unit⟩
  have r := o.grade g u
  obtain ⟨i,ne,k⟩ := meets h.unit
  have n : response (coord F j) (c • blade j d v) i ≠ 0 := by
    rw [map_smul,direction h.clear,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero e k
  obtain ⟨_,_,q,v⟩ := u.supported i ne
  obtain ⟨rfl,rfl⟩ := (g.bound m).1.read_pair j i n
  rw [q,v] at a
  exact ⟨⟨x,c,e,a⟩,r.support,r.zero⟩

end

end

end NR53.Wedge.Recover
