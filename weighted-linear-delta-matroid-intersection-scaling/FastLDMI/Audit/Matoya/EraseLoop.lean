import FastLDMI.Audit.Matoya.Cursor

/-! # Erasing the cursors recovers Matoya's precise write and visit order -/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

open FieldCheck.Address
variable {d : Axis I} {step : I → Report K B → Prop} {P : I → Execution B → Prop}
    {Q : B → I → Execution B → Prop} {body : B → I → Report K B → Prop}
    {m m' : Buffer B} {t : Report K Unit} {r : Report K B} {v : I → B}
    {b : B} {l : List I} {j n : ℕ}

theorem Fill.erase (ok : ∀ i a, step i a → P i a.erase) (e : Aligned d l j n)
    (f : Fill d step n j m m' t) (w : represents d v m') :
    Writes P v l t.erase := by
  induction l generalizing j m t with
  | nil =>
    cases f with
    | done => rfl
    | more y _ _ _ => exact False.elim (y.ne e.nil.symm)
  | cons i l ih =>
    obtain ⟨u,h,k⟩ := e.more
    cases f with
    | done => exact False.elim (Nat.lt_irrefl _ u)
    | @more _ q _ _ a t _ g y rest =>
      have z := offset_injective d (h.trans g.symm)
      subst q
      have c := w i
      rw [h,rest.before (Nat.lt_succ_self _),Function.update_self] at c
      rw [Writes,Report.erase_write]
      exact ⟨_,_,ok _ _ y,(Option.some.inj c).symm,ih k rest,rfl⟩

theorem Materialized.erase (ok : ∀ i a, step i a → P i a.erase)
    (e : Aligned d l 0 n) (f : Materialized d step n v t) : Writes P v l t.erase := by
  obtain ⟨_,h,w⟩ := f (fun _ => none)
  exact h.erase ok e w

theorem Fold.erase (ok : ∀ b i a, body b i a → Q b i a.erase) (e : Aligned d l j n)
    (f : Fold d body n j b r) : Visits Q l b r.erase := by
  induction l generalizing j b r with
  | nil =>
    cases f with
    | done => rfl
    | more y _ _ _ => exact False.elim (y.ne e.nil.symm)
  | cons i l ih =>
    obtain ⟨u,h,k⟩ := e.more
    cases f with
    | done => exact False.elim (Nat.lt_irrefl _ u)
    | @more _ q _ a t _ g y rest =>
      have z := offset_injective d (h.trans g.symm)
      subst q
      rw [Visits,Report.erase_next]
      exact ⟨_,_,ok _ _ _ y,ih k rest,rfl⟩

end FastLDMI.Audit.Matoya
