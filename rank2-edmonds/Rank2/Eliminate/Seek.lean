import Rank2.Eliminate.Split

/-! Projection of Boolean combinations. In a conjunctive branch both
conditions refer to the same value of the distinguished variable. -/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate

def seek : Fml → Bool → System → (System → Fml) → Fml
  | .yes, b, s, k => if b then k s else .no
  | .no, b, s, k => if b then .no else k s
  | .eq t r, b, s, k =>
    read (t.add r.neg) s (fun u p => k (u.require b p.num))
  | .not f, b, s, k => seek f (!b) s k
  | .and f g, true, s, k => seek f true s (fun u => seek g true u k)
  | .and f g, false, s, k => .or (seek f false s k) (seek g false s k)
  | .or f g, true, s, k => .or (seek f true s k) (seek g true s k)
  | .or f g, false, s, k => seek f false s (fun u => seek g false u k)

variable {K : Type} [Field K] [DecidableEq K] {x : ℕ → K} {Q : K → Prop}
  {s u : System} {t r : Tm} {p : Ratio}

theorem record_eq (hp : Records x (t.add r.neg) s u p) (b : Bool) (z : K) :
    (u.require b p.num).Sat x z ↔
      u.Sat x z ∧ (Fml.eq t r).eval (theory (prepend z x)) = b := by
  by_cases hz : u.Sat x z
  · obtain ⟨_,hd,he⟩ := hp z hz
    have heq : (p.num.poly x).eval z = 0 ↔ t.eval (prepend z x) = r.eval (prepend z x) := by
      rw [he,mul_eq_zero,or_iff_left hd,Tm.eval,Tm.eval,← sub_eq_add_neg,sub_eq_zero]
    cases b <;> simp [hz,heq,Fml.eval,theory]
  · cases b <;> simp [hz]

omit [DecidableEq K] in
theorem alternatives {P R : K → Prop} :
    ((∃ z, s.Sat x z ∧ P z ∧ Q z) ∨ (∃ z, s.Sat x z ∧ R z ∧ Q z)) ↔
      ∃ z, s.Sat x z ∧ (P z ∨ R z) ∧ Q z := by
  simp only [or_and_right,and_or_left,exists_or]

theorem seek_iff (f : Fml) (b : Bool) (s : System) (k : System → Fml)
    (hk : ∀ u, (k u).holds x ↔ ∃ z, u.Sat x z ∧ Q z) :
    (seek f b s k).holds x ↔
      ∃ z, s.Sat x z ∧ f.eval (theory (prepend z x)) = b ∧ Q z := by
  induction f generalizing s k b Q with
  | yes => cases b <;> simp [seek,Fml.eval,hk]
  | no => cases b <;> simp [seek,Fml.eval,hk]
  | eq t r =>
    rw [seek]
    apply read_iff
    intro u p hp
    simp only [hk,record_eq hp,and_assoc]
  | not f ih =>
    rw [seek,ih _ _ _ hk]
    cases b <;> simp [Fml.eval]
  | and f g ih jh =>
    cases b with
    | false =>
      rw [seek,Fml.holds_or,ih _ _ _ hk,jh _ _ _ hk,alternatives]
      have h (a b : Bool) : (a && b) = false ↔ a = false ∨ b = false := by
        cases a <;> cases b <;> decide
      simp only [Fml.eval,h]
    | true =>
      rw [seek,ih _ _ _ (fun u => jh true u k hk)]
      simp [Fml.eval,and_assoc]
  | or f g ih jh =>
    cases b with
    | false =>
      rw [seek,ih _ _ _ (fun u => jh false u k hk)]
      simp [Fml.eval,and_assoc]
    | true =>
      rw [seek,Fml.holds_or,ih _ _ _ hk,jh _ _ _ hk,alternatives]
      simp [Fml.eval]

def project (f : Fml) : Fml := seek f true .initial System.finish

theorem project_iff [IsAlgClosed K] (x : ℕ → K) (f : Fml) :
    (project f).holds x ↔ ∃ z, f.holds (prepend z x) := by
  rw [project,seek_iff (Q := fun _ => True) _ _ _ _
    (fun s => by simpa using System.finish_ok x s)]
  simp only [System.start,true_and,and_true,Fml.holds]

end Rank2.Synth.Eliminate
