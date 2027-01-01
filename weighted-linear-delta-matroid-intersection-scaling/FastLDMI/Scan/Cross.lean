import FastLDMI.Scan.Dual

/-!
# The final partition satisfies the block-substitution conditions

All statements commute with arbitrary field extension. This gives
both the computed certificate on the original table and the one used
to analyse the formal response over the rational function field.
-/
open Matrix LDMI
open scoped Matrix
namespace FastLDMI.Scan.State
open Star
variable {V K F : Type} [Fintype V] [DecidableEq V] [Field K] [Field F]
  {D : Data V K} {M : Model D} {s : State V K}
  {φ : K →+* F} {i j : V} {u v : V → F}

theorem lift_vector_dot (φ : K →+* F) (u : V → F) (s : State V K) (i : V) :
    u ⬝ᵥ lift φ (s.vector i) = u i - φ (s.coeff i) * u (s.side i) := by
  rw [vector,lift_col,col,dotProduct_sub,dotProduct_smul,dot_unit,dot_unit,smul_eq_mul]

namespace Valid
variable (h : s.Valid M)

def across (h : s.Valid M) (φ : K →+* F) :=
  φ.mapMatrix D.B - h.frame.inside (φ.mapMatrix D.B)

include h

theorem across_alt (φ : K →+* F) : Alt (h.across φ) := by
  have g : Alt (φ.mapMatrix D.B) := by
    constructor
    · intro i; exact (congrArg φ (h.facts.prop.alt.diag i)).trans (map_zero φ)
    · intro i j; exact (congrArg φ (h.facts.prop.alt.skew i j)).trans (map_neg φ _)
  refine alt_of_quad fun x => ?_
  rw [across,sub_mulVec,dotProduct_sub,alternating g,
    alternating (h.frame.inside_alt g),sub_zero]

theorem across_same (n : 0 < s.stamp i) (eq : s.tag i = s.tag j) (x : s.mode j = .full) :
    (h.across φ *ᵥ lift φ (s.vector i)) j = 0 := by
  change h.frame.mode j = .full at x
  rw [across,sub_mulVec,Pi.sub_apply,Frame.inside_vec,if_pos x,h.cut_in n eq,sub_self]

theorem across_out (n : 0 < s.stamp i) (ne : s.tag i ≠ s.tag j) :
    (h.across φ *ᵥ lift φ (s.vector i)) j = φ (s.row D (some i) j) := by
  rw [across,sub_mulVec,Pi.sub_apply,Frame.inside_vec,h.cut_out n ne,mulVec_zero,
    Pi.zero_apply,ite_self,sub_zero,lift_mul]
  rfl

theorem same_pin (n : 0 < s.stamp i) (m : 0 < s.stamp j)
    (eq : s.tag i = s.tag j) (p : s.mode j = .pin) : i = j := by
  have q := (has_tag eq).1.trans p
  have e := h.shape.alone q
  rw [eq,h.shape.alone p,(h.pin_side n q).1,(h.pin_side m p).1] at e
  exact e.symm

theorem cross_col (n : 0 < s.stamp i) : s.Silent φ (h.across φ *ᵥ lift φ (s.vector i)) := by
  intro j m
  have y := h.local_col m
  by_cases g : s.tag i = s.tag j
  · rcases h.eligible m with ⟨p,_⟩|⟨f,_⟩
    · rw [h.same_pin n m g p,dotProduct_comm,alternating (h.across_alt φ)]
    rw [lift_vector_dot,h.across_same n g f,h.across_same n (g.trans y.symm)
      ((has_tag y).1.trans f),mul_zero,sub_zero]
  rw [lift_vector_dot,h.across_out n g,h.across_out n (fun e => g (e.trans y)),
    ← map_mul,← map_sub,← vector_dot,h.orth m (a := some i) n g,map_zero]

end Valid

namespace Closed
variable (h : s.Closed M)
include h

theorem source (φ : K →+* F) : h.valid.frame.In (lift φ (s.label D)) (lift φ D.c) := by
  apply h.incoming
  · intro i n
    rw [lift_dot]
    have e : D.c ⬝ᵥ s.vector i = 0 := h.valid.orth n (a := none) (known_none s) trivial
    rw [e,map_zero]
  · intro i off
    have e : D.c i = 0 := h.off off (known_none s)
    rw [lift,e,map_zero]

theorem off_col (g : s.mode j = .off) : s.Silent φ (h.valid.across φ *ᵥ unitVec F j) := by
  intro i n
  have d : s.tag i ≠ s.tag j :=
    fun e => (h.valid.eligible n).active ((has_tag e).1.trans g)
  rw [dotProduct_comm,alternate (h.valid.across_alt _),unit_dot,h.valid.across_out n d,
    h.off g (a := some i) n,map_zero,neg_zero]

theorem cross (φ : K →+* F) (v : V → F) (o : h.valid.frame.Out (lift φ (s.label D)) v) :
    h.valid.frame.In (lift φ (s.label D)) (h.valid.across φ *ᵥ v) := by
  apply h.incoming
  · intro i n
    rw [dotProduct_comm,alternate (h.valid.across_alt φ),dotProduct_comm v,
      h.kills (h.valid.cross_col n) o,neg_zero]
  · intro i g
    rw [← unit_dot i (h.valid.across φ *ᵥ v),alternate (h.valid.across_alt φ),dotProduct_comm v,
      h.kills (h.off_col g) o,neg_zero]

end Closed
end FastLDMI.Scan.State
