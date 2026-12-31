import Rank2.OnlineExtension.Digits

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExtension.Span
open Online
open UniformDense (Post)
variable {d m n p e q a b c i j k u v r w N : ℕ}
variable {K : Type} [Field K] {x y z : K} {B : List (K × K)}

/-- It suffices to test the pairwise products of the retained generators. -/
def Closed (p : ℕ) (B : List (K × K)) :=
  ∀ u ∈ B, ∀ v ∈ B, eval p B (u.1*v.1) = 0

def Carrier (p : ℕ) (B : List (K × K)) := {x : K | eval p B x = 0}

variable [Fact p.Prime] [CharP K p]

omit [CharP K p] in
theorem generators (h : Valid p B) (u : K × K) (hu : u ∈ B) : eval p B u.1 = 0 := by
  induction B with
  | nil => simp at hu
  | cons a l ih =>
    obtain ⟨b,t⟩ := a
    rw [Valid] at h
    obtain ⟨hl,rfl,ht⟩ := h
    rcases List.mem_cons.mp hu with hh|hh
    · rw [hh];exact here ht
    · exact grow _ (ih hl hh) _

theorem digit_mul (L : List (K × K)) (h : ∀ u ∈ L, eval p B (u.1*x) = 0) (i : ℕ) :
    eval p B (digits p L i * x) = 0 := by
  induction L generalizing i with
  | nil => rw [digits,zero_mul,zero]
  | cons a l ih =>
    obtain ⟨b,t⟩ := a
    have hb : eval p B (b*x) = 0 := h _ (List.mem_cons_self)
    have hl : ∀ u ∈ l, eval p B (u.1*x) = 0 := fun u h' => h u (List.mem_cons_of_mem _ h')
    rw [digits,add_mul,mul_assoc,add,scale,hb,mul_zero,zero_add,ih hl]

theorem multiply (h : Valid p B) (hc : Closed p B)
    (hx : eval p B x = 0) (hy : eval p B y = 0) : eval p B (x*y) = 0 := by
  obtain ⟨i,_,rfl⟩ := to_digits h hx
  obtain ⟨j,_,rfl⟩ := to_digits h hy
  refine digit_mul _ (fun u hu => ?_) _
  rw [mul_comm]
  exact digit_mul _ (fun v hv => hc v hv u hu) _

theorem finite (h : Valid p B) : Finite (Carrier p B) := by
  let f : Fin (size p B) → Carrier p B := fun i => ⟨digits p B i,of_digits h i⟩
  apply Finite.of_surjective f
  intro x
  obtain ⟨i,hi,hx⟩ := to_digits h (show eval p B x.val = 0 from x.property)
  exact ⟨⟨i,hi⟩,Subtype.ext hx⟩

theorem inverse (h : Valid p B) (hc : Closed p B) (hu : eval p B 1 = 0)
    (hx : eval p B x = 0) : eval p B x⁻¹ = 0 := by
  by_cases hz : x=0
  · rw [hz,inv_zero,zero]
  let _ : Finite (Carrier p B) := finite h
  let f : Carrier p B → Carrier p B :=
    fun y => ⟨x*y.val,multiply h hc hx y.property⟩
  have hf : Function.Injective f :=
    fun _ _ he => Subtype.ext (mul_left_cancel₀ hz (congrArg Subtype.val he))
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective hf ⟨1,hu⟩
  have he : x*y.val = 1 := congrArg Subtype.val hy
  rw [inv_eq_of_mul_eq_one_right he]
  exact y.property

def field (h : Valid p B) (hc : Closed p B) (hu : eval p B 1 = 0) : Subfield K where
  carrier := Carrier p B
  zero_mem' := zero _ _
  one_mem' := hu
  add_mem' := by
    intro x y hx hy
    change eval p B (x+y) = 0
    rw [add,show eval p B x = 0 from hx,show eval p B y = 0 from hy,add_zero]
  neg_mem' := by
    intro x hx
    change eval p B (-x) = 0
    rw [neg,show eval p B x = 0 from hx,neg_zero]
  mul_mem' := fun hx hy => multiply h hc hx hy
  inv_mem' := fun _ hx => inverse h hc hu hx

omit [Fact p.Prime] [CharP K p] in
theorem degree_pos (hu : eval p B 1 = 0) : 0 < B.length := by
  cases B
  · exact (one_ne_zero hu).elim
  · simp

end Rank2.OnlineExtension.Span
