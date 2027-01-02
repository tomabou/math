import NR15.Flag.LaneCross

/-! Online version of the LF8 charge. The interval records and
the dimensions controlling the fee remain proof indices, so issuing
one task does not require the next task or its data. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lane
open NR53 NR15.Run Roster Finset
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t a b L : ℕ}

open Assembly.Cache

def result (x : Tray F) := Assembly.run (ready read (problem x) x)
def bill (δ : ℝ) (x : Tray F) (n c p : ℕ) :=
  Assembly.fee δ (problem x) n (9*c) (8*p)

structure Permit (x : Tray F) (n c p : ℕ) : Prop where
  plan : Assembly.Plan (problem x) n (9*c) (8*p)

namespace Permit
variable {δ : ℝ} {x : Tray F} {c p : ℕ}
    {ι : Type*} {a : ι → Tray F}

theorem of_route {D : Type*} [DecidableEq D] {S : Finset D} (r : Route x S)
    (u : 0 < cols x) (v : 0 < rows x) (h : cols x ≤ n) (g : rows x ≤ n)
    (b : 0 < cap x) (s : min (cols x) (rows x) ≤ cap x * cap x)
    (l : 6 * len x ≤ cap x) (f : Ordered x)
    (d : S.card ≤ c) (k : ∑ i ∈ S, r.record.marks i ≤ p) :
    Permit x n c p := by
  refine ⟨u,v,h,g,b,r.unit,s,?_,legal_rows x,convex f,?_⟩
  · change width _ _ * len x ≤ cap x * level x
    apply le_trans _ (Nat.mul_le_mul_right (level x) l)
    rw [mul_right_comm 6]
    apply Nat.mul_le_mul_right
    unfold width
    have := r.unit
    split <;> omega
  intro i hi
  exact (r.record.bound hi).trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ d)) (Nat.mul_le_mul_left _ k))

theorem correct (a : Permit x n c p) (u : i < rows x) (v : j < cols x) :
    result x i j = ∑ t ∈ range (len x), increase x i j t := by
  refine ((install_plan (g:=source read (problem x) x) a.plan).correct u v).trans
    ((applies_eq read a.plan.legal u v).trans ?_)
  refine sum_congr rfl ?_
  intro t w
  rw [event_eq u (mem_range.mp w)]
  exact query _ _ _ _

theorem floor (a : Permit x n c p) : 1 ≤ bill δ x n c p := a.plan.budget δ

theorem area (a : Permit x n c p) (d : 0 < δ) :
    (cols x:ℝ)*rows x ≤ bill δ x n c p := a.plan.area d.le

theorem paid_result (d : 0 < δ) (n c p : ι → ℕ)
    (q : ∀ i, Permit (a i) (n i) (c i) (p i)) :
    Paid F a (result ∘ a) (fun i => bill δ (a i) (n i) (c i) (p i)) := by
  let g := request ∘ a
  let u := fun i => 9*c i
  let v := fun i => 8*p i
  have ok : ∀ i, Assembly.Plan (g i).1 (n i) (u i) (v i) := fun i => (q i).plan
  have h := paid_request (F:=F) (a:=a) (fun i => (q i).floor (δ:=δ))
    (fun i => (q i).plan.yPos) (fun i => (q i).plan.init δ)
  exact (h.seq (paid_ready read fixed_read d g n u v ok)).seq
    (Assembly.paid_run d (fun i => ready read (problem (a i)) (a i)) n u v
      (fun i => install_plan (ok i)))

end Permit
end NR15.Flag.Lane
