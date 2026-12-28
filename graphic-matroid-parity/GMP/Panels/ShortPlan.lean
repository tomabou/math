import GMP.Panels.Short

/-!
# Common signal semantics for exact and auxiliary descents
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch Stack UMP.Root

variable {n : ℕ} {B : Board (Fin n)} {L : Guide B} {u : Front (Fin n)}
  {i j a b : Fin n} {z : Alert}

theorem Ready.level (h : Ready L u i j) : B.level i = B.level j := by
  cases h with
  | one e => rw [e]
  | pair reach => exact reach.level

theorem Ready.pending (h : Ready L u i j) : u.keep i = true ∧ u.keep j = true := by
  cases h with
  | one e _ hi => exact ⟨hi,e ▸ hi⟩
  | pair _ req => exact ⟨req.1,req.2.1⟩

theorem Ready.both (h : Ready L u i j) (diff : i ≠ j) :
    B.Reach i j ∧ u.Request i j := by
  cases h with
  | one e => contradiction
  | pair reach req => exact ⟨reach,req⟩

theorem Ready.alone (h : Ready L u i j) (eq : i = j) : L.ordinary i := by
  cases h with
  | one _ o => exact o
  | pair _ req => exact False.elim (req.2.2 (congrArg u.tint eq))

theorem Plan.answered {e : Event (Fin n)}
    (acc : B.Accurate u) (req : u.Request i j)
    (law : Answered B.A u u i j e) (code : Indicates Fin.val e z.1) :
    Plan L u i j z := by
  have diff : i ≠ j := fun eq => req.2.2 (congrArg u.tint eq)
  cases e with
  | eraseLeft => exact .left code (law.resolve_right (by rintro ⟨_,bad,_⟩; contradiction))
  | eraseRight => exact .right code (law.resolve_right (by rintro ⟨_,bad,_⟩; contradiction))
  | equal =>
    obtain ⟨a,b,t⟩ := law.resolve_right (by rintro ⟨_,bad,_⟩; contradiction)
    exact .join (.inl code) diff (acc.cert.join_equal req.1 req.2.1 a b t)
  | mono D =>
    apply Plan.join (.inr code) diff
    rcases law with h|⟨_,_,one,hj,a,b⟩
    · obtain ⟨a,b,t,v⟩ := h
      exact acc.cert.join_support req.1 req.2.1 a b t v
    · exact acc.cert.isolated req one hj a b
  | down a b => exact .descend code law.descend.1 law.descend.2

def reflect (z : Alert) : Run Alert :=
  branch (lt z.1.1 2) (fun _ =>
    Cost.bind (sub 1 z.1.1) fun tag => ret ((tag,z.1.2),z.2)) (fun _ => ret z)

theorem reflect_expr : Expr Bit reflect := by certify_cost

theorem reflect_cost (z : Alert) : (reflect z).2 ≤ 4 := by
  by_cases c : z.1.1 < 2 <;> simp [reflect,branch,lt,Cost.bind,sub,ret,c]

theorem reflect_fixed (h : 2 ≤ z.1.1) : (reflect z).1 = z := by
  simp [reflect,branch,lt,not_lt_of_ge h,ret]

theorem Plan.reflect (law : Plan L u i j z) (levels : B.level i = B.level j) :
    Plan L u j i (Short.reflect z).1 := by
  cases law with
  | left tag empty => exact .right (by simp [Short.reflect,branch,tag,lt,sub,ret]) empty
  | right tag empty => exact .left (by simp [Short.reflect,branch,tag,lt,sub,ret]) empty
  | join tag diff cert =>
    rw [reflect_fixed (by omega)]
    refine .join tag diff.symm ?_
    intro a b ha hb e
    apply cert a b ha hb
    simp only [Front.join,merge] at e ⊢
    grind
  | descend code req minor =>
    rw [reflect_fixed (by rw [code]; dsimp only; decide)]
    exact .descend code req (Cross.swap_columns minor)
  | single code same keep contact =>
    rw [reflect_fixed (by rw [code]; dsimp only; decide)]
    exact .single code same.symm keep (same ▸ contact)
  | live code lower ord keep use =>
    rw [reflect_fixed (by rw [code]; dsimp only; decide)]
    exact .live code (levels ▸ lower) ord keep use
  | independent code lower eq oa ob req use =>
    rw [reflect_fixed (by rw [code]; dsimp only; decide)]
    exact .independent code (levels ▸ lower) eq oa ob req use

end GMP.Panels.Short
