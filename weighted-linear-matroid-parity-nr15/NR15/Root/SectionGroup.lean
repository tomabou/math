import NR15.Root.CastNormal

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

open DNS.Spine DNS
variable {D E : Finset T} {u v w₀ : ↥T → F} {o : AllOrNone h T}
  {a₀ : ∀ i, h (h i) = h i}

inductive Section (I F : Type)
  | first (S : Finset I) (i : I) (c : I → F)
  | second (S : Finset I) (i : I)

namespace Section
def axes : Section I F → Finset I
  | first S .. | second S .. => S

def pin : Section I F → I
  | first _ i _ | second _ i => i

def W : Section I F → Set (I → F)
  | first S _ c => slice S c
  | second _ i => {axis F i}

def Cert (K : Matrix I I F) (h : I → I) : Section I F → Prop
  | first S i c => AllOrNone h S ∧ End S c (axis F i) ∧ Filled K h S c
  | second S i => UnitStar h i S

variable {l : Section I F}

theorem Cert.closed (a : Cert K h l) : AllOrNone h l.axes := by
  cases l with
  | first => exact a.1
  | second S i =>
    change UnitStar h i S at a
    exact fun j m k w => (a.2 _).mpr (w.trans ((a.2 _).mp m))

theorem Cert.atPin (a : Cert K h l) : l.pin ∈ l.axes := by
  cases l with
  | first S i c =>
    by_contra n
    have z := a.2.1.on i n
    simp [axis] at z
  | second S i => exact UnitStar.mem a

theorem Cert.barrier (a : Cert K h l) (s : Stars K h) : Barrier K h l.axes l.W := by
  cases l with
  | first => exact a.2.1.barrier s a.1
  | second => exact UnitStar.barrier a s

def lift : Section T F → Section I F
  | first D i c => first (castOut D) i.val (extend T c)
  | second D i => second (castOut D) i.val

variable {m : Section T F}

@[simp] theorem lift_axes (m : Section T F) : m.lift.axes = castOut m.axes := by
  cases m <;> rfl

theorem extend_axis (i : T) : extend T (axis F i) = axis F i.val := by
  ext j
  by_cases b : j ∈ T
  · simp [extend,b,axis,Pi.single_apply,Subtype.ext_iff]
  simp [extend,b,axis,show j ≠ i.val from fun e => b (e.symm ▸ i.property)]

theorem Cert.lift (o : AllOrNone h T) (s : Stars K h)
    (a : Cert (within T K) (owner o s.idem) m) :
    Cert K h m.lift := by
  cases m with
  | first D i c =>
    refine ⟨cast_all a.1,?_,?_⟩
    · rw [← extend_axis]
      exact cast_end (by rw [cut_extend]; exact a.2.1)
    exact cast_filled (o:=o) (a₀:=s.idem) (by rw [cut_extend]; exact a.2.2)
  | second D i =>
    change UnitStar (owner o s.idem) i D at a
    have b : h i.val = i.val := congrArg Subtype.val a.1
    refine ⟨b,fun j => ?_⟩
    constructor
    · intro t
      obtain ⟨v,u,rfl⟩ := mem_image.mp t
      exact congrArg Subtype.val ((a.2 v).mp u)
    intro t
    let w : T := ⟨j,o _ i.property _ (t.trans b.symm)⟩
    exact (mem_out w).mpr ((a.2 _).mpr (Subtype.ext t))

theorem in_lift (a : x ∈ m.lift.W) : ∃ y ∈ m.W, x = extend T y := by
  cases m with
  | first D i c =>
    change x ∈ slice (castOut D) (extend T c) at a
    refine ⟨cut T x,?_,?_⟩
    · have z := cut_slice a
      rwa [cut_extend] at z
    apply sub_eq_zero.mp
    apply ((a.1.mono (sub_out _)).sub (extend_on _ _)).cut_eq_zero
    rw [show cut T (x - extend T (cut T x)) =
      cut T x - cut T (extend T (cut T x)) from rfl,cut_extend,sub_self]
  | second D i =>
    refine ⟨axis F i,Set.mem_singleton _,?_⟩
    rw [extend_axis]
    exact a

theorem lift_later (a : Later (within T K) m.W D) :
    Later K m.lift.W (castOut D) := by
  intro x y i q
  obtain ⟨z,t,rfl⟩ := in_lift y
  obtain ⟨j,v,rfl⟩ := mem_image.mp q
  rw [cast_dot]
  exact a _ t _ v

theorem lift_space (o : AllOrNone h T) (s : Stars K h)
    (a : m.W ⊆ Space (within T K) (owner o s.idem) univ (cut T c)) :
    m.lift.W ⊆ Space K h T c := by
  intro x t
  obtain ⟨y,u,rfl⟩ := in_lift t
  simpa only [cast_full] using cast_space o s.idem (a u)

end Section

end NR15.Root.Flag
