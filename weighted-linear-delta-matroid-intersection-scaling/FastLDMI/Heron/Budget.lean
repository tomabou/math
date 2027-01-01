import FastLDMI.Heron.Assembly

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Heron
open Global.Finder Arms Polar Star Crane Pulse
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}
variable {M : List (V l)} {c : Crown S h l M} {b : V l}
attribute [local instance 2000] instBEqOfDecidableEq
variable {R : List (V l)} {D : Axis (V l)} {w₀ : Axis U} {n : ℕ}


theorem install_time (w₀ : Axis U) (D : Axis (V l)) (S : Slots U) (h k p : U)
    (B : Matrix U U K) (q : U → ℤ) (f : U → K)
    (T r : Fin l.length → U) (M : List (V l)) (z : M.length ≤ D.len) :
    (install w₀ D S h k p B q f T r M).time ≤ 300*(w₀.len+D.len+1)*(l.length+1) := by
  have a₁ := head_time D S T
  have a₂ := group_time w₀ S h D M
  have a₃ := mates_time D r
  have a₄ := projection_time D T
  have a₅ := (dummy_ok D).2
  have a₆ := enlarge_time w₀ D r B
  have a₇ := table_cost D (group w₀ S h D M).val h M (headMap D S T).val z
  have a₈ := fringe_time D (group w₀ S h D M).val
  have a₉ := promote_time D f
  simp only [install,bind_time,ref_time,majorArms_time]
  ring_nf at a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ ⊢
  omega

include w in
theorem charge_setup (o : Roster S h l) (w₀ : Axis U) (D : Axis (V l)) (k p : U) :
    (assemble w₀ D S h k p B q f).time ≤ 1500*(w₀.len+1) * Heavy.side S h := by
  have c := ordered (w:=w) w₀ l
  have z : (order w₀ l S h).val.length ≤ D.len := by
    have y := Crown.length (w:=w) (c:=c)
    have e := total S h
    rw [width];omega
  have u := install_time w₀ D S h k p B q f l.get
    (prior w₀ S l l.get).val (order w₀ l S h).val z
  have v := prior_time w₀ S l l.get
  have e := order_time w₀ l S h
  have d := dimension o D w₀
  have b := roster_bound o
  have y : D.len * l.length ≤ 2*(w₀.len+1)*l.length :=
    Nat.mul_le_mul_right _ (by omega)
  apply le_trans (b:=1500*(w₀.len+1)*(l.length+1)) _ (Nat.mul_le_mul_left _ b)
  simp only [assemble,bind_time,vector_time,vector_val]
  ring_nf at u v e y ⊢
  omega

end
end FastLDMI.Heron
