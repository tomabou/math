import Rank2.Merge.Ribbon

/-! Producing a table of constant-size determinants by indexed loads. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Fast Polynomial Code
variable {P : ℕ[X]}

abbrev Rows (t c u r : ℕ) := Table (Fin t) (Chart 1 c u r)

inductive Key (t u r : ℕ) where
  | item (i : Fin t) (j : Slot u r)
  | gate (i : Fin t) (v : Bool)
  | idle (v : Bool)

def pick (c : ℕ) : Key t u r → Code (Rows t c u r) (Test c)
  | .item i j =>
    let a : Code (Rows t c u r) (Chart 1 c u r) := .atIdx .arg i
    .pair (a.seq .fst) (.pair (.atIdx (a.seq (.seq .snd .fst)) j)
       (.pair (.atIdx (a.seq (.seq .snd (.seq .snd .fst))) j)
         (.tab fun m => .get (a.seq (.seq .snd (.seq .snd .snd))) m j)))
  | .gate i v =>
    .pair (.seq (.atIdx .arg i) .fst)
      (.pair (.lit v) (.pair (.tab fun _ => .lit false) (.tab fun _ => .lit false)))
  | .idle v =>
    .pair (.pair (.tab fun _ => .lit false) (.tab fun _ => .tab fun _ => .lit false))
      (.pair (.lit v) (.pair (.tab fun _ => .lit false) (.tab fun _ => .lit false)))

def pickW (c : ℕ) := 500+500*c+500*c*c

theorem pick_cap (c : ℕ) (j : Key t u r) : cap (pick c j) ≤ pickW c := by
  cases j <;> simp [pick,cap,Code.atIdx,Code.get,Block,pickW] <;> nlinarith

def fixed (A : Wire) (c : ℕ) (v : Bool) : Code A (Point (Test.size c)) :=
  .tab fun j => .lit (v && decide (j.val = 0))

def load (c : ℕ) (j : Key t u r) : Code (Rows t c u r) (Point (Test.size c)) :=
  match j with
  | .gate _ false => fixed _ c false
  | .idle v => fixed _ c v
  | _ => (pick c j).seq (Test.coefficients c)
def loadW (c : ℕ) :=
  pickW c + cap (Test.coefficients c) * (pickW c + 1) + Test.size c * 4

variable [DecidableEq K] (a : Fin t → Chart 1 c u r K)

theorem load_ok (ha : ∀ i, Good g h (a i)) (j : Key t u r) :
    Cost g (load c j) a (val (load c j) a) (loadW c) (loadW c*(h+1)) := by
  have hb : Low g h (Rows t c u r) a := fun i =>
    ⟨(ha i).1,(ha i).2.1,(ha i).2.2.1,(ha i).2.2.2.1⟩
  have hcap : cap (load c j) ≤ loadW c := by
    have hm : cap ((pick c j).seq (Test.coefficients c)) ≤ loadW c := by
      rw [cap,loadW]
      have := pick_cap c j
      apply le_trans _ (Nat.le_add_right ..)
      gcongr
    cases j with
    | item i j => exact hm
    | gate i v =>
      cases v
      · simp [load,cap,fixed,loadW]
      · exact hm
    | idle v => simp [load,cap,fixed,loadW]
  exact (Cost.static (load c j) hb).weaken hcap (Nat.mul_le_mul_right _ hcap)

theorem load_item (i : Fin t) (j : Slot u r) :
    poly (val (load c (.item i j)) a) = numer (a i) j := rfl

theorem fixed_value {A : Wire} (x : A K) (v : Bool) :
    poly (val (fixed A c v) x) = if v then 1 else 0 := by
  let p : K[X] := if v then 1 else 0
  have he : val (fixed A c v) x = vec (Test.size c) p := by
    funext i
    cases v <;> simp [fixed,vec,p,coeff_one,eq_comm]
  rw [he]
  exact (short_of_degree (p:=p) (n:=Test.size c)
    (by cases v <;> simp [p,Test.size])).encode

theorem load_gate (i : Fin t) (v : Bool) :
    poly (val (load c (.gate i v)) a) = if v then denom (a i).1 else 0 := by
  cases v
  · rw [load,fixed_value]; rfl
  · rfl

end Rank2.Merge
