import GMP.Queries.Posts.Credit

/-!
# Replacing a pair of records under the currently registered name
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ} {i : Fin n}

def replace (f : System R Y) (r : R) (z : State f × ℕ × Duo R) :=
  Cost.bind (Registry.probe (z.1,z.2.1)) fun w =>
  frame (Classes.change r f.device.update) (z.1.1,z.1.2,(z.2.1,w.2.2),z.2.2)

theorem replace_checked (f : System R Y) (r : R) (e : Scalar Bit R) :
    Checked Bit (replace f r) := by
  certify_cost [Registry.probe_expr (S := Full f),change_checked e f.checks.update r]

def Plan.repair (π : Plan f n) := repairCost π.b (π.A*f.price π.h)+5

theorem Holds.replace (h : Holds x u s y a φ k) (kept : u.keep i = true)
    (d : Duo R) (ok : x.labels (a.setIfInBounds i.val d)) :
    let z := Posts.replace f π.r (s,i.val,d)
    ∃ j, Holds x u z.1 y (a.setIfInBounds i.val d) φ j ∧ z.2+j ≤ π.repair+k := by
  let l := Registry.physical φ u
  let t := Registry.row l i
  have hit : Registry.rows l = t ::ₘ Registry.rows (l.erase i) := Registry.rows_erase kept
  have reg := h.reg.active
  have law := Registry.legal l
  change Registry.rows (Registry.physical φ u) = _ at hit
  rw [hit] at reg
  change Registry.Legal n (Registry.rows (Registry.physical φ u)) at law
  rw [hit] at law
  have fund := π.σ.funded (x.active y h.env)
  obtain ⟨j,next,pay⟩ := change_spec fund reg law d
  rw [← hit] at next
  simp only [Posts.replace,h.reg.probe i,Cost.bind,frame]
  refine ⟨j,⟨h.lower,h.env,ok,⟨h.reg.index,h.reg.lists,next⟩⟩,?_⟩
  change 4 + (Classes.change π.r f.device.update (s.2,t,d)).2+1+j ≤ _
  unfold Plan.repair
  omega

theorem Holds.replace_paid (h : Holds x u s y a φ (least x u s))
    (kept : u.keep i = true) (d : Duo R) (ok : x.labels (a.setIfInBounds i.val d))
    (dec : π.remaining (a.setIfInBounds i.val d) < π.remaining a)
    {c : ℕ} (bill : π.repair+c ≤ π.savings) :
    let z := Posts.replace f π.r (s,i.val,d)
    Good x u z.1 ∧ Posts.spare π z.1 < Posts.spare π s ∧ z.2+credit x u z.1+c ≤ credit x u s := by
  obtain ⟨j,out,pay⟩ := h.replace kept d ok
  have lt := dec
  rw [← out.spare,← h.spare] at lt
  have a := Nat.mul_le_mul_right π.savings lt
  rw [Nat.succ_mul] at a
  have b := out.credit_le
  unfold Registry.allowance at b
  refine ⟨out.good,lt,?_⟩
  change _ + credit x u _ + c ≤ Registry.allowance _ _ _ + _ + x.reserve
  unfold Registry.allowance
  omega

end GMP.Queries.Posts
