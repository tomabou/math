import FastLDMI.Window.Layering.Tables

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform Foil Spool Stride
noncomputable section
namespace Layering
open Canopy MM
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J D E : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {c : V → Twig V K} {p : Twig V K}
  {d₀ d₁ : Board V K} {order order' refs roots : List V}
variable {β : MM.Bank} {hb : 0 < b} {next : Runner V K} {fee N₀ : ℕ}
  {ε α : ℝ} {u : Out V K} {ans : Result (Out V K)}
variable [DecidableEq K]

def load (v : Axis V) (x : Store V K) :=
  let f := Tables.fresh v x.B
  let z := Tables.blank v
  let y := Twin.start v f.val z.val
  (⟨⟨plate x,y.value⟩,f.time+z.time+y.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .write,.write,.write,.write,.write,.write,.write,.write,.write,.write]⟩ :
    Result (Board V K))

theorem scale_unit (n fee : ℕ) (u : 0 < b) :
    (n+1)^2 ≤ (fee+600)*(n+1)^2*b :=
  le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_mul_of_pos_right _ u)

theorem load_ok (v : Axis V) (u : 0 < b) (fee : ℕ)
    (t : Skin P Y x) (s : Alt x.B) (p : Closed x.m (· ∈ E))
    (q : ∀ i, Before n Y (· ∈ E) x i d) (m : d ≤ b*b) :
    let z := load v x
    z.value.low = x ∧ z.value.stream.events = [] ∧
    Input v P Y E v.indices n b d z.value ∧
    z.cost ≤ 10*((fee+600)*(v.len+1)^2*b) := by
  obtain ⟨-,c⟩ := Tables.fresh_ok v x.B
  obtain ⟨-,a⟩ := Tables.blank_ok (K:=K) v
  obtain ⟨h,r,w,l,o,-,j⟩ := Twin.start_ok v false x.m u x.B (0 : Matrix V V K) fee
  let y := load v x
  have e : y.value.low = x :=
    congrArg (plate x).atB w
  have w' : y.value.stream.main = x.B := w
  have l' : y.value.stream.forms = 0 := l
  have r' : y.value.stream.events = [] := r
  refine ⟨e,r',⟨⟨?_,?_,?_,v.nodup,?_,?_,?_⟩,?_,?_,h⟩,?_⟩
  · rw [e]; exact t
  · rw [w']; exact s
  · rw [l']; exact fun _ _ _ => rfl
  · rw [e]
    change _ ≤ v.len
    rw [v.length_eq,← card_univ]; exact Crown.spare_bound univ x.m
  · rw [r',List.length_nil,zero_add]; exact le_rfl
  · change (Twin.start v x.B (0 : Matrix V V K)).value.turns b + d ≤ _
    rw [o,zero_add]; exact m
  · rw [e]; exact p
  · rw [e]; exact q
  change (Tables.fresh v x.B).time+(Tables.blank (K:=K) v).time+
    (Twin.start v x.B (0 : Matrix V V K)).cost+40 ≤ _
  have f : 1 ≤ (v.len+1)^2 := Nat.succ_le_of_lt (by positivity)
  have g : 600*(v.len+1)^2 ≤ (fee+600)*(v.len+1)^2*b :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_mul_of_pos_right _ u)
  unfold Session.fare at j
  rw [show (fee+600)*(v.len+1)*(1*(v.len+1)+0*b) = (fee+600)*(v.len+1)^2 by ring] at j
  have := Nat.le_mul_of_pos_right ((fee+600)*(v.len+1)^2) u
  omega

end Layering

end
end FastLDMI.Gliding
