import NR53.Fibres

/-! Separate an arbitrary set of scalar feedback parameters into
the components of a fixed generic point (the two arguments differ). -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
section
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} (R : Hubs D H) (t s : U → F) (k : H)

def restrict := D.part s (R.group t k)
def localOut (c : I → F) := w D.B (R.restrict t s k) c
theorem restrict_eq (v : I → F) :
    R.restrict t s k *ᵥ v = R.cut t k (D.L s *ᵥ v) := by
  unfold restrict Family.L Family.part group
  rw [sum_mulVec,sum_mulVec,sum_filter]
  ext j
  rw [cut]
  simp only [Finset.sum_apply,ite_sum_zero,ite_apply,Pi.zero_apply]
  apply sum_congr rfl
  intro i _
  rw [smul_mulVec,Pi.smul_apply]
  by_cases e : R.ofAxis j = R.tag i
  · rw [e]
  · simp [R.on_tag e]

theorem restrict_here (v : I → F) : R.Here t k (R.restrict t s k *ᵥ v) := by
  rw [restrict_eq]; exact R.localize _ _ _

theorem restrict_input (v : I → F) :
    R.restrict t s k *ᵥ R.cut t k v = R.restrict t s k *ᵥ v := by
  unfold restrict Family.part
  rw [sum_mulVec,sum_mulVec]
  apply sum_congr rfl
  intro i hi
  have e := (mem_filter.mp hi).2
  have a : R.Linked t k (R.ofAxis (R.hub (R.tag i))) := by rwa [R.own]
  have b : R.Linked t k (R.ofAxis (R.tip i)) := e
  rw [smul_mulVec,smul_mulVec,R.act,R.act,cut,ite_eq_left a,cut,ite_eq_left b]

theorem cut_out (a : D.Firm s) (c : I → F) :
    R.Here t k (R.localOut t s k c) := by
  have h : Good D.B (R.restrict t s k) := a _
  rw [localOut,h.response]
  exact R.restrict_here _ _ _ _

theorem local_action (a : D.Firm s) (c : I → F) :
    R.localOut t s k c = R.restrict t s k *ᵥ (c + D.B *ᵥ R.localOut t s k c) :=
  (a _).response c

theorem local_add (x y : I → F) :
    R.localOut t s k (x+y) = R.localOut t s k x + R.localOut t s k y := by
  simp only [localOut,w,mulVec_add]

theorem local_smul (x : I → F) (c : F) :
    R.localOut t s k (c • x) = c • R.localOut t s k x := by
  simp only [localOut,w,mulVec_smul]

theorem local_match (v u : I → F) (a : R.cut t k v = R.cut t k u) :
    R.localOut t s k v = R.localOut t s k u := by
  unfold localOut w
  rw [← R.restrict_input t s k v,a,R.restrict_input]

variable {R t k s} {x v : I → F}

theorem Here.single {i : I} (p : R.Linked t k (R.ofAxis i)) :
    R.Here t k (axis F i) := by
  intro j h
  exact Pi.single_eq_of_ne (show j ≠ i from fun e => h (by rw [e]; exact p)) _

theorem Here.linear {z : I → F} (a : R.Here t k x) (b : R.Here t k z) (d : F) :
    R.Here t k (x - d • z) := by
  intro i h
  simp [a _ h,b _ h]

theorem local_ratio {f : I → F} (ne : R.cut t k f ≠ 0)
    (h : ∀ x, R.Here t k x → x ⬝ᵥ f = 0 → x ⬝ᵥ v = 0) :
    ∃ b : F, R.cut t k v = b • R.cut t k f := by
  obtain ⟨i,q⟩ := dot_separates ne
  rw [cut] at q
  split at q
  next p =>
    refine ⟨v i / f i,?_⟩
    ext j
    by_cases u : R.Linked t k (R.ofAxis j)
    · have a := h _ ((Here.single u).linear (Here.single p) (f j / f i))
        (by rw [sub_dotProduct,smul_dotProduct,axis_dot,axis_dot,smul_eq_mul,
          div_mul_cancel₀ _ q,sub_self])
      rw [sub_dotProduct,smul_dotProduct,axis_dot,axis_dot,smul_eq_mul,sub_eq_zero] at a
      rw [Pi.smul_apply,cut,cut,ite_eq_left u,ite_eq_left u,smul_eq_mul,a]
      field_simp
    · simp [cut,u]
  · exact (q rfl).elim

end

/-! An input to one component from any combination of the other
components satisfies its local linear restrictions. -/
section
open Matrix Finset
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {t s : U → F} {k : H} {x v : I → F}

def Admissible (R : Hubs D H) (t : U → F) (k : H) (v : I → F) : Prop :=
  (R.Full t k → ∀ x, R.Here t k x → x ⬝ᵥ R.normal t k = 0 → x ⬝ᵥ v = 0) ∧
  (¬R.Full t k → v (R.hub k) = 0) ∧
  (R.Silent t k → ∀ i, R.ofAxis i = k → v i = 0)

variable [Infinite F] (g : D.Generic t)
include g

theorem initial_ok (R : Hubs D H) (k : H) : R.Admissible t k D.c := by
  refine ⟨fun b x h e => ?_,fun u => ?_,fun a => a.initial g⟩
  · rw [dotProduct_comm]; exact (full_member g b h e).input_zero g
  · have z := not_ne_iff.mp u
    have q := (given g R).contact_zero g z
    change D.c (R.hub k)+(D.B *ᵥ D.out t) (R.hub k) = 0 at z
    rwa [q,add_zero] at z

theorem external_ok (a : R.Target t x) (k : H) :
    R.Admissible t k (D.B *ᵥ (x-R.cut t k x)) := by
  have p := a.remote k
  exact ⟨fun b _ l q => p.separate g b (R.remote _ _ _) l q,
    fun b => p.contact_zero g (not_ne_iff.mp b),fun h _ e => p.contact_zero g (h _ e)⟩

theorem locked_dir (s : U → F) (b : ¬R.Full t k) (h : R.Admissible t k v) :
    R.Line t k (R.restrict t s k *ᵥ v) := by
  classical
  rw [restrict,Family.part,sum_mulVec]
  apply Line.sum
  intro i hi
  rw [smul_mulVec]
  apply Line.smul
  have d := ((mem_filter.mp hi).2).locked g b
  rw [R.act,← d,h.2.1 b,zero_smul,zero_sub]
  refine ⟨⟨_,(neg_smul _ _).symm⟩,fun z => ?_⟩
  rw [h.2.2 z _ d.symm,zero_smul,neg_zero]

theorem locked_out (b : ¬R.Full t k) (a : D.Firm s) (h : R.Admissible t k v) :
    R.Line t k (R.localOut t s k v) := by
  have o : Good D.B (R.restrict t s k) := a _
  apply reflect_mem (1-R.restrict t s k*D.B).mulVecLin o.ok.inject (R.lines t k)
  · intro x hx
    change R.Line t k x at hx
    change R.Line t k ((1-R.restrict t s k*D.B) *ᵥ x)
    rw [sub_mulVec,one_mulVec,← mulVec_mulVec]
    have p : R.Admissible t k (D.B *ᵥ x) := by
      refine ⟨fun f => (b f).elim,fun _ => ?_,fun z i _ => ?_⟩
      · obtain ⟨r,rfl⟩ := hx.1
        rw [mulVec_smul,Pi.smul_apply,axis,mulVec_single_one]
        change r • D.B (R.hub k) (R.hub k) = 0
        rw [D.form.diagonal,smul_zero]
      · rw [hx.2 z,mulVec_zero]; rfl
    exact (R.lines t k).sub_mem hx (locked_dir g s b p)
  · change R.Line t k ((1-R.restrict t s k * D.B) *ᵥ R.localOut t s k v)
    rw [localOut,o.fundamental]
    exact locked_dir g s b h

omit [Infinite F] in
theorem full_out (b : R.Full t k) (a : D.Firm s) (h : R.Admissible t k v) :
    R.localOut t s k v ⬝ᵥ R.normal t k = 0 := by
  have o : Good D.B (R.restrict t s k) := a _
  obtain ⟨d,p⟩ := local_ratio (b.normal_ne g) (h.1 b)
  rw [← R.cut_smul] at p
  rw [R.local_match t s k _ _ p,R.local_smul,smul_dotProduct,dotProduct_comm,
    localOut,o.orthogonal,smul_zero]

end

/-! A response can be solved locally on every connected component.
The remaining system is injective on the full ambient space. Hence
its restriction to the predicted response space is onto. -/
section
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} (R : Hubs D H) (t s : U → F)

def patch (v : H → I → F) (i : I) :=
  R.localOut t s (R.ofAxis i) (v (R.ofAxis i)) i

def feed (x : I → F) (k : H) := D.B *ᵥ (x - R.cut t k x)

def cross : (I → F) →ₗ[F] (I → F) where
  toFun := fun x => R.patch t s (R.feed t x)
  map_add' := by
    intro x y; ext i
    dsimp only [patch,feed]
    rw [cut_add,add_sub_add_comm,mulVec_add,local_add,Pi.add_apply]; rfl
  map_smul' := by
    intro d x; ext i
    dsimp only [patch,feed]
    rw [cut_smul,← smul_sub,mulVec_smul,local_smul]; rfl

variable {R t s} {k l : H} {x : I → F}
theorem Linked.restrict (h : R.Linked t k l) (s : U → F) :
    R.restrict t s k = R.restrict t s l := by
  apply Matrix.mulVec_injective
  funext v
  rw [restrict_eq,restrict_eq,h.cut]

theorem Linked.feed (h : R.Linked t k l) (x : I → F) :
    R.feed t x k = R.feed t x l := by
  rw [Hubs.feed,Hubs.feed,h.cut]

variable (a : D.Firm s)
include a

theorem patch_eq {v : H → I → F}
    (h : ∀ k l, R.Linked t k l → v k = v l) (k : H) :
    R.cut t k (R.patch t s v) = R.localOut t s k (v k) := by
  ext i
  rw [cut]
  split
  next b => rw [patch,← h _ _ b,localOut,localOut,b.restrict s]
  next b => exact ((R.cut_out t s k a _ ) i b).symm

theorem cross_eq (R : Hubs D H) (t : U → F) (k : H) (x : I → F) :
    R.cut t k (R.cross t s x) = R.localOut t s k (R.feed t x k) :=
  patch_eq a (v := R.feed t x) (fun _ _ h => h.feed _) _

theorem cross_inj (R : Hubs D H) (t : U → F) :
    Function.Injective ((LinearMap.id : (I → F) →ₗ[F] (I → F)) - R.cross t s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x p
  have q : x = R.cross t s x := sub_eq_zero.mp p
  have k : x = D.L s *ᵥ D.B *ᵥ x := by
    apply R.cut_ext t
    intro k
    have b := congrArg (R.cut t k) q
    rw [cross_eq a] at b
    nth_rw 1 [b]
    rw [local_action _ _ _ _ a,← b,feed,← mulVec_add,sub_add_cancel,restrict_eq]
  apply a.good.ok
  rw [sub_mulVec,one_mulVec,← mulVec_mulVec,sub_eq_zero]
  exact k

theorem local_equation (R : Hubs D H) (t : U → F) (k : H) :
    R.cut t k (D.out s) =
    R.localOut t s k (D.c + R.feed t (D.out s) k) := by
  have b : Good D.B (R.restrict t s k) := a _
  apply b.unique
  rw [feed,add_assoc,← mulVec_add,sub_add_cancel,restrict_eq]
  have h : D.out s = D.L s *ᵥ (D.c+D.B *ᵥ D.out s) := a.good.response _
  exact congrArg (R.cut t k) h

theorem equation (R : Hubs D H) (t : U → F) :
    ((LinearMap.id : (I → F) →ₗ[F] (I → F)) - R.cross t s) (D.out s) = R.patch t s (fun _ => D.c) := by
  change D.out s - R.cross t s (D.out s) = _
  apply R.cut_ext t
  intro k
  rw [cut_sub,cross_eq a,patch_eq a (fun _ _ _ => rfl),R.local_equation a t k,
    local_add,add_sub_cancel_right]

variable [Infinite F] (g : D.Generic t)
include g

theorem patch_ok {v : H → I → F} (h : ∀ k l, R.Linked t k l → v k = v l)
    (p : ∀ k, R.Admissible t k (v k)) : R.Target t (R.patch t s v) := by
  exact ⟨fun k b => by rw [patch_eq a h]; exact full_out g b a (p k),
    fun k b => by rw [patch_eq a h]; exact locked_out g b a (p k)⟩

theorem any_out (R : Hubs D H) : R.Target t (D.out s) := by
  apply reflect_mem _ (cross_inj a R t) (R.predicted t)
  · intro x p
    exact (R.predicted t).sub_mem p
      (patch_ok a g (v := R.feed t x) (fun _ _ h => h.feed _) (external_ok g p))
  · rw [equation a]
    exact patch_ok a g (fun _ _ _ => rfl) (initial_ok g R)

end

end NR53.Skew.Hubs
