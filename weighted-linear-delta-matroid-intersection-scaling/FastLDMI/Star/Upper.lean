import FastLDMI.Star.Frame

/-!
# Upper bound for any valid static search result

A full component permits every output orthogonal to its label. It
accepts inputs proportional to the label. Only the hub of a pin
component can be an output, and no contact reaches an inactive component.
-/
open Matrix LDMI Finset
open scoped Matrix
namespace FastLDMI.Star

variable {V F : Type} [Fintype V] [DecidableEq V] [Field F]
  {hub : V → V} {i : V}

theorem pencil_arm (fix : ∀ j, hub (hub j) = hub j) (arm : hub i ≠ i)
    (z v : V → F) : (pencil hub z *ᵥ v) i = z i * v (hub i) := by
  have h (j : V) : hub j ≠ i := by rintro rfl; exact arm (fix _)
  simp only [pencil_vec,Finset.sum_apply,J_vec,Pi.smul_apply,smul_eq_mul,
    Pi.sub_apply,delta,if_neg (h _),mul_zero,sub_zero]
  simp [mul_ite]

namespace Frame
variable (p : Frame hub) {f u v : V → F} {S T : System V F}

structure Out (f v : V → F) : Prop where
  off : ∀ i, p.mode i = .off → v i = 0
  pin : ∀ i, p.mode i = .pin → hub i ≠ i → v i = 0
  full : ∀ i, p.mode i = .full → f ⬝ᵥ p.cut i v = 0

structure In (f v : V → F) : Prop where
  off : ∀ i, p.mode i = .off → v i = 0
  pin : ∀ i, p.mode i = .pin → v (hub i) = 0
  full : ∀ i, p.mode i = .full → ∃ a : F, p.cut i v = a • p.cut i f

variable {p}

theorem Out.zero (p : Frame hub) (f : V → F) : p.Out f 0 :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ => by simp⟩

theorem Out.add (x : p.Out f u) (y : p.Out f v) : p.Out f (u+v) :=
  ⟨fun i h => by simp [x.off i h,y.off i h],
   fun i h g => by simp [x.pin i h g,y.pin i h g],
   fun i h => by rw [cut_add,dotProduct_add,x.full i h,y.full i h,add_zero]⟩

theorem Out.smul (x : p.Out f v) (a : F) : p.Out f (a • v) :=
  ⟨fun i h => by simp [x.off i h],
   fun i h g => by simp [x.pin i h g],
   fun i h => by rw [cut_smul,dotProduct_smul,x.full i h,smul_zero]⟩

def space (p : Frame hub) (f : V → F) : Submodule F (V → F) :=
  ⟨⟨⟨p.Out f,fun x y => Out.add x y⟩,Out.zero p f⟩,fun t _ hx => Out.smul hx t⟩

omit [Fintype V] in
theorem In.add (x : p.In f u) (y : p.In f v) : p.In f (u+v) := by
  refine ⟨fun i h => by simp [x.off i h,y.off i h],
    fun i h => by simp [x.pin i h,y.pin i h],?_⟩
  intro i h
  obtain ⟨a,ha⟩ := x.full i h
  obtain ⟨b,hb⟩ := y.full i h
  exact ⟨a+b,by rw [cut_add,ha,hb,add_smul]⟩

omit [Fintype V] in
theorem In.smul (x : p.In f v) (t : F) : p.In f (t • v) := by
  refine ⟨fun i h => by simp [x.off i h],fun i h => by simp [x.pin i h],?_⟩
  intro i h
  obtain ⟨a,ha⟩ := x.full i h
  exact ⟨t*a,by rw [cut_smul,ha,smul_smul]⟩

structure Local (p : Frame hub) (S T : System V F) : Prop where
  hub_eq : S.hub = hub
  common : T.L = S.L
  block : T.B = p.inside S.B

namespace Local
variable (loc : p.Local S T)
include loc

theorem cut_L (i : V) (v : V → F) :
    p.cut i (T.L *ᵥ v) = T.L *ᵥ p.cut i v := by
  rw [loc.common,System.L,loc.hub_eq,p.cut_pencil]

theorem cut_Q (i : V) (v : V → F) :
    p.cut i (T.Q *ᵥ v) = T.Q *ᵥ p.cut i v := by
  rw [T.resolve_iff]
  have e := T.resolve_iff (x := T.Q *ᵥ v) (v := v) |>.mp rfl
  nth_rw 1 [e]
  rw [loc.cut_L,cut_add,loc.block,inside_cut]

theorem transfer (h : p.In f v) : p.Out f (T.Q *ᵥ v) := by
  refine ⟨?_,?_,?_⟩
  · intro i off
    have z : p.cut i v = 0 := by
      rw [← p.cut_zero i]
      exact p.cut_eq.mpr fun j g => h.off j ((p.same g).trans off)
    rw [← p.cut_self i (T.Q *ᵥ v),loc.cut_Q,z,mulVec_zero]
    rfl
  · intro i pin arm
    have fix (j) : hub (hub j) = hub j := by rw [← loc.hub_eq]; exact S.fixed j
    have e := T.resolve_iff (x := T.Q *ᵥ v) (v := v) |>.mp rfl
    nth_rw 1 [e]
    rw [loc.common,System.L,loc.hub_eq,pencil_arm fix arm,Pi.add_apply,h.pin i pin,
      zero_add,loc.block,p.inside_vec,p.same (p.group i),pin]
    simp
  · intro i full
    obtain ⟨a,ha⟩ := h.full i full
    rw [← p.cut_cut i,← p.cut_dot,loc.cut_Q,ha,mulVec_smul,dotProduct_smul,
      alternating T.altQ,smul_zero]

theorem upper (src : p.In f S.c)
    (cross : ∀ x, p.Out f x → p.In f ((S.B - p.inside S.B) *ᵥ x)) : p.Out f S.w := by
  apply System.stable loc.common (p.space f)
  intro x hx
  rw [loc.block]
  exact loc.transfer (src.add (cross x hx))

theorem internal (src : p.In f S.c)
    (cross : ∀ x, p.Out f x → p.In f ((S.B - p.inside S.B) *ᵥ x))
    (hi : p.mode i = .full) : ∃ a : F, p.cut i S.w = a • (T.Q *ᵥ p.cut i f) := by
  have e : S.w = T.Q *ᵥ (S.c + (S.B - T.B) *ᵥ S.w) :=
    (System.subdivide loc.common).mpr rfl
  rw [loc.block] at e
  obtain ⟨a,ha⟩ := (src.add (cross _ (loc.upper src cross))).full i hi
  exact ⟨a,by rw [e,loc.cut_Q,ha,mulVec_smul]⟩

end Local
end Frame
end FastLDMI.Star
