import Rank2.OnlineExtension.Enumerate

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExtension.Span
open Online
open UniformDense (Post)
variable {d m n p e q a b c i j k u v r w N : ℕ}
variable {K : Type} [Field K] {x y z : K} {B : List (K × K)}

namespace Pool

/-- The closure proof gives an actual subfield of the caller's field.
A restricted entry uses the same scalar representation. -/
structure Small (s : Pool K p d) : Prop where
  below : s.card < d
  unit : eval p s.cols 1 = 0
  closed : Closed p s.cols

namespace Small
open UniformDense (fill fill_ok fillW)
variable {s : Pool K p d} [Fact p.Prime] [CharP K p] {z : Vector K d}

def ground (t : Small s) : Subfield K := field s.valid t.closed t.unit

def input (t : Small s) (B : Buf m K) (h : s.seen B) : Basic m t.ground :=
  ⟨fun i j => ⟨B.1 i j,h.2.1 i j t.below⟩,
    fun i j => ⟨B.2.1 i j,h.2.2.1 i j t.below⟩,
    fun i j => ⟨B.2.2 i j,h.2.2.2 i j t.below⟩⟩

theorem recovered (t : Small s) (B : Basic m K) (h : s.seen B.buf) :
    (t.input B.buf h).map t.ground.subtype = B := rfl

def lift (t : Small s) (hp : p < d) (hz : ∀ i, z.get i = (i.val:K))
    (i : Fin s.card) : Run t.ground :=
  let v := form z hp s.cols i.val
  have hv : v.val ∈ t.ground := by
    change eval p s.cols (form z hp s.cols i.val).val = 0
    rw [(form_ok hp hz _ _).val]
    exact of_digits s.valid _
  ⟨⟨v.val,hv⟩,v.work+8,v.peak⟩

def enumerate (t : Small s) (hp : p < d) (hz : ∀ i, z.get i = (i.val:K)) :
    Run (Vector t.ground s.card) := fill (t.lift hp hz)

theorem enumerate_ok (t : Small s) (hp : p < d) (hz : ∀ i, z.get i = (i.val:K)) :
    Post (t.enumerate hp hz) (64*(s.card+1)*limit d) 0
      (fun v => ∀ i : Fin s.card, (v.get i).val = digits p s.cols i.val) := by
  have h (i : Fin s.card) : Post (t.lift hp hz i) (8+s.cols.length*32+8) 0
      (fun y => y.val = digits p s.cols i.val) :=
    let r := form_ok hp hz s.cols i.val
    ⟨r.val,Nat.add_le_add_right r.work _,r.peak⟩
  refine (fill_ok h).mono ?_ le_rfl
  have hu := s.bound
  rw [s.length] at hu
  have h₁ : 1 ≤ limit d := by unfold limit;omega
  have ht := Nat.mul_le_mul_left s.card hu
  have hv := Nat.mul_le_mul_left s.card h₁
  unfold fillW
  ring_nf at hv ht ⊢
  omega

theorem bijective (t : Small s) (hp : p < d) (hz : ∀ i, z.get i = (i.val:K)) :
    Function.Bijective (t.enumerate hp hz).val.get := by
  have h := (t.enumerate_ok hp hz).val
  constructor
  · intro i j he
    have ht := congrArg Subtype.val he
    rw [h,h] at ht
    exact Fin.ext (unique s.valid (i.isLt.trans_le s.eqn.le) (j.isLt.trans_le s.eqn.le) ht)
  intro x
  obtain ⟨i,hi,he⟩ := to_digits s.valid (show eval p s.cols x.val = 0 from x.property)
  exact ⟨⟨i,hi.trans_le s.eqn.ge⟩,Subtype.ext ((h _).trans he)⟩

omit [Fact p.Prime] [CharP K p] in
theorem degree (t : Small s) : 0 < s.count := by rw [s.length];exact degree_pos t.unit

omit [Fact p.Prime] [CharP K p] in
theorem cardinal (s : Pool K p d) : s.card = p^s.count := by rw [s.length];exact s.eqn

end Small
end Pool

end Rank2.OnlineExtension.Span
