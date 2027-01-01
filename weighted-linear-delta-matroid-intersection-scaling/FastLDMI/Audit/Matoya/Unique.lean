import FastLDMI.Audit.Matoya.Cursor

/-! # Determinacy includes every computed argument and every written position -/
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

theorem Fill.unique (ok : ∀ i a b, step i a → step i b → a = b)
    {m'' : Buffer B} {t' : Report K Unit}
    (f : Fill d step n j m m' t) (g : Fill d step n j m m'' t') :
    m' = m'' ∧ t = t' := by
  induction f generalizing m'' t' with
  | done =>
    cases g with
    | done => exact ⟨rfl,rfl⟩
    | more h _ _ _ => exact False.elim (Nat.lt_irrefl _ h)
  | more h k x _ ih =>
    cases g with
    | done => exact False.elim (Nat.lt_irrefl _ h)
    | more _ k' x' r =>
      cases offset_injective d (k.trans k'.symm)
      cases ok _ _ _ x x'
      obtain ⟨rfl,rfl⟩ := ih r
      exact ⟨rfl,rfl⟩

theorem Materialized.unique (ok : ∀ i a b, step i a → step i b → a = b)
    {v' : I → B} {t' : Report K Unit}
    (f : Materialized d step n v t) (g : Materialized d step n v' t') :
    v = v' ∧ t = t' := by
  obtain ⟨m,a,h⟩ := f (fun _ => none)
  obtain ⟨m',b,k⟩ := g (fun _ => none)
  obtain ⟨rfl,rfl⟩ := a.unique ok b
  exact ⟨funext fun i => Option.some.inj ((h i).symm.trans (k i)),rfl⟩

theorem Fold.unique (ok : ∀ b i a c, body b i a → body b i c → a = c)
    {r' : Report K B} (f : Fold d body n j b r) (g : Fold d body n j b r') :
    r = r' := by
  induction f generalizing r' with
  | done =>
    cases g with
    | done => rfl
    | more h _ _ _ => exact False.elim (Nat.lt_irrefl _ h)
  | more h k x _ ih =>
    cases g with
    | done => exact False.elim (Nat.lt_irrefl _ h)
    | more _ k' x' u =>
      cases offset_injective d (k.trans k'.symm)
      cases ok _ _ _ _ x x'
      cases ih u
      rfl

end FastLDMI.Audit.Matoya
